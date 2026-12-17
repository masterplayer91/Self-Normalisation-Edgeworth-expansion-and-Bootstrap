import EmpiricalRankLaws
open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalJitterRoot
open Experiments Specification EmpiricalRankEvents
variable {n p:ℕ}

def length (v:Fin n→ℝ):ℝ:=sqrt (∑i,(v i)^2)
private def eucl (v:Fin n→ℝ):EuclideanSpace ℝ (Fin n):=(EuclideanSpace.equiv (Fin n) ℝ).symm v
private theorem length_norm (v:Fin n→ℝ):length v=‖eucl v‖:=by
  rw [EuclideanSpace.norm_eq]
  change sqrt (∑i,(v i)^2)=sqrt (∑i,‖v i‖^2)
  simp [Real.norm_eq_abs]

theorem normsum (v:Fin n→ℝ): |∑i,v i|≤sqrt n*length v:=by
  have h:=sum_mul_sq_le_sq_mul_sq (univ:Finset (Fin n)) (fun _=>(1:ℝ)) v
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at h
  have q:=Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs,Real.sqrt_mul (Nat.cast_nonneg n)] at q

theorem length_lipschitz (v w:Fin n→ℝ){h:ℝ}(hp:0≤h)(dist:∀i,|v i-w i|≤h):
    |length v-length w| ≤sqrt n*h:=by
  rw [length_norm v,length_norm w]
  apply (abs_norm_sub_norm_le _ _).trans
  rw [EuclideanSpace.norm_eq]
  change sqrt (∑i,‖v i-w i‖^2)≤sqrt n*h
  have e:=sum_le_sum (s:=univ) (fun i _=>pow_le_pow_left₀ (abs_nonneg (v i-w i)) (dist i) 2)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
  have b:=sqrt_le_sqrt e
  rwa [sqrt_mul (Nat.cast_nonneg n),sqrt_sq hp] at b

theorem root_stable (v w:Fin n→ℝ){h A:ℝ}(hp:0≤h)(ap:0<A)
    (low:A≤length v)(dist:∀i,|v i-w i|≤h):
    |Deletion.root v-Deletion.root w|≤2*n*h/A:=by
  have Lv:0<length v:=ap.trans_le low
  have Lw:0≤length w:=sqrt_nonneg _
  have bound (y:Fin n→ℝ):|Deletion.root y|≤sqrt n:=by
    change |(∑i,y i)/length y|≤_
    by_cases zero:length y=0
    · simp [zero,sqrt_nonneg]
    rw [abs_div,abs_of_nonneg (show 0≤length y from sqrt_nonneg _),div_le_iff₀ (lt_of_le_of_ne (show 0≤length y from sqrt_nonneg _) (Ne.symm zero))]
    exact normsum y
  have prod (y:Fin n→ℝ):(Deletion.root y)*length y=∑i,y i:=by
    change ((∑i,y i)/length y)*length y=_
    by_cases z:length y=0
    · have c:=normsum y
      rw [z,mul_zero] at c
      simp [z,abs_nonpos_iff.mp c]
    exact div_mul_cancel₀ _ z
  have bl:=length_lipschitz v w hp dist
  have sn:0≤sqrt n:=sqrt_nonneg _
  have step : |(∑i,v i)-(∑i,w i)|≤n*h:=by
    rw [←sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>dist i)
  have dec:(Deletion.root v-Deletion.root w)*length v=((∑i,v i)-(∑i,w i))+Deletion.root w*(length w-length v):=by
    rw [←prod v,←prod w];ring
  rw [le_div_iff₀ ap]
  calc |Deletion.root v-Deletion.root w| * A ≤ |Deletion.root v-Deletion.root w| *length v:=mul_le_mul_of_nonneg_left low (abs_nonneg _)
       _=|((∑i,v i)-(∑i,w i))+Deletion.root w*(length w-length v)|:=by rw [←dec,abs_mul,abs_of_pos Lv]
       _≤ |(∑i,v i)-(∑i,w i)| + |Deletion.root w*(length w-length v)|:=abs_add_le _ _
       _≤(n:ℝ)*h+sqrt n*(sqrt n*h):=by
          rw [abs_mul,abs_sub_comm (length w) (length v)]
          exact add_le_add step (mul_le_mul (bound _) bl (abs_nonneg _) sn)
       _=_:=by rw [←mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg n)];ring

/-- A pathwise comparison on the actual array. A lower energy bound for the
original array suffices, even if a perturbed column has zero denominator. -/
theorem maximum_stable [NeZero p](s:Target)(x y:Rows n p){h A:ℝ}(hp:0≤h)(ap:0<A)
    (low:∀j,A≤columnNorm x j)(dist:∀i j,|x i j-y i j|≤h):
    |maximum s x-maximum s y|≤2*n*h/A:=by
  let B:=2*n*h/A
  have comp(j:Fin p):|coordScore s (component x j)-coordScore s (component y j)|≤B:=by
    have q:=root_stable (fun i=>x i j) (fun i=>y i j) hp ap (low j) (fun i=>dist i j)
    cases s with
    | upper=>exact q
    | absolute=>exact (abs_abs_sub_abs_le_abs_sub ..).trans q
  have incl(v:Rows n p)(j:Fin p):coordScore s (component v j)≤maximum s v:=
    (maximum_le_iff s v (maximum s v)).mp le_rfl j
  apply abs_le.mpr
  constructor
  · have l:maximum s y≤maximum s x+B:=(maximum_le_iff ..).mpr (fun j=>by linarith [(abs_le.mp (comp j)).1,incl x j])
    linarith
  · have l:maximum s x≤maximum s y+B:=(maximum_le_iff ..).mpr (fun j=>by linarith [(abs_le.mp (comp j)).2,incl y j])
    linarith

end SelfNormalized.EmpiricalJitterRoot
#print axioms SelfNormalized.EmpiricalJitterRoot.maximum_stable
