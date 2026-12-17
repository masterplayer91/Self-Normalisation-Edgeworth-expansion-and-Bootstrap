import KeptRows
import EmpiricalGroupSmoothing
open MeasureTheory Real Set Finset MvPolynomial
open scoped BigOperators Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments EmpiricalTube TrueBoundedComponent PolynomialBandShift EmpiricalFrequency PolynomialJitter EmpiricalOrdinary
variable {p k d:ℕ}[NeZero p]

def faceMat (F:Frame p k d)(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(j:Fin p)(i:Fin k):ℝ:=
  if F.ex i=Finsupp.single j 1 then s j else if deg (F.ex i)=2 then Q j i else 0

def moveFreq (F:Frame p k d)(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(v:EV p):V k:=
  fun i=>∑j,v j * faceMat F s Q j i

def faceMap (F:Frame p k d)(s c:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(x:V p):EV p:=
  (EuclideanSpace.equiv (Fin p) ℝ).symm (fun j=>c j+∑i,faceMat F s Q j i*features F i x)

theorem face_meas (F:Frame p k d)(s c:Fin p→ℝ)(Q:Fin p→Fin k→ℝ):Measurable (faceMap F s c Q):=by
  apply (EuclideanSpace.measurableEquiv (Fin p)).symm.measurable.comp
  apply measurable_pi_lambda;intro j
  apply measurable_const.add;apply Finset.measurable_sum;intro i _
  apply measurable_const.mul
  unfold features;simp only [eval_monomial,one_mul,Finsupp.prod];fun_prop

private theorem independent_slot {j l:Fin p} (h:Finsupp.single j (1:ℕ)=Finsupp.single l 1):j=l:=by
  by_contra z;have q:=congrFun (congrArg DFunLike.coe h) j;simp [Finsupp.single_apply,z,Ne.symm z] at q

theorem freq_bounds (F:Frame p k d)(one:1≤d)(s:Fin p→ℝ)(Q:Fin p→Fin k→ℝ){B:ℝ}(B1:1≤B)
    (signs:∀j,|s j|=1)(bounds:∀j i,|Q j i|≤B)(v:EV p):
    ‖v‖≤sqrt p*‖moveFreq F s Q v‖ ∧ ‖moveFreq F s Q v‖≤(p:ℝ)*B*‖v‖:=by
  let w:=moveFreq F s Q v
  have coord(j:Fin p):|v j|≤‖w‖:=by
    obtain ⟨l,hl⟩:=F.complete (Finsupp.single j 1) (by simp) (by simpa [deg] using one)
    have eq:w l=v j*s j:=by
      change (∑a,v a*faceMat F s Q a l)=_
      rw [sum_eq_single j]
      · simp [faceMat,hl]
      · intro i _ neq
        have z:Finsupp.single j (1:ℕ)≠Finsupp.single i 1:=fun eq=>neq (independent_slot eq).symm
        simp [faceMat,hl,z,deg]
      · simp
    have H:=norm_le_pi_norm w l
    rwa [eq,Real.norm_eq_abs,abs_mul,signs,mul_one] at H
  constructor
  · rw [EuclideanSpace.norm_eq]
    have a:=sum_le_sum (s:=univ) (fun j _=>pow_le_pow_left₀ (abs_nonneg (v j)) (coord j) 2)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at a
    rw [←sqrt_sq (norm_nonneg w),←sqrt_mul (Nat.cast_nonneg p)]
    simpa only [Real.norm_eq_abs] using sqrt_le_sqrt a
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro i;rw [Real.norm_eq_abs]
    apply (abs_sum_le_sum_abs ..).trans
    have e:=sum_le_sum (s:=univ) (fun j _=>show |v j*faceMat F s Q j i|≤‖v‖*B by
      rw [abs_mul]
      apply mul_le_mul _ _ (abs_nonneg _) (norm_nonneg _)
      · simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le v j)
      · unfold faceMat;split
        · rw [signs];exact B1
        · split;exact bounds j i;simp;linarith)
    apply e.trans_eq
    simp;ring

theorem face_char (F:Frame p k d)(μ:Measure (V p))(s c:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)(v:EV p):
    ‖charFun (μ.map (faceMap F s c Q)) v‖=‖cf F μ (moveFreq F s Q v)‖:=by
  have point(x:V p):⟪faceMap F s c Q x,v⟫=(∑i,moveFreq F s Q v i*features F i x)+∑j,v j*c j:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑i,v i*(c i+∑j,faceMat F s Q i j*features F j x))=_
    simp only [mul_add,sum_add_distrib,moveFreq,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f:=fun i j=>(v j*faceMat F s Q j i)*features F i x)]
    simp [mul_assoc,add_comm]
  unfold charFun
  rw [integral_map (face_meas F s c Q).aemeasurable
    (show Continuous (fun y:EV p=>Complex.exp (((⟪y,v⟫:ℝ):ℂ)*Complex.I)) by fun_prop).measurable.aestronglyMeasurable]
  simp_rw [point,Complex.ofReal_add,add_mul,Complex.exp_add]
  rw [integral_mul_const,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one];rfl

theorem transformed_gap (F:Frame p k d)(one:1≤d)(μ:Measure (V p))(s c:Fin p→ℝ)(Q:Fin p→Fin k→ℝ)
    {b R ρ B:ℝ}(B1:1≤B)(sg:∀j,|s j|=1)(bd:∀j i,|Q j i|≤B)
    (gap:∀t∈band b R,‖cf F μ t‖≤ρ)(v:EV p)(lo:sqrt p*b≤‖v‖)(hi:(p:ℝ)*B*‖v‖≤R):
    ‖charFun (μ.map (faceMap F s c Q)) v‖≤ρ:=by
  rw [face_char]
  obtain ⟨l,h⟩:=freq_bounds F one s Q B1 sg bd v
  exact gap _ ⟨le_of_mul_le_mul_left (lo.trans l) (sqrt_pos.mpr (by exact_mod_cast (NeZero.pos p))),h.trans hi⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.transformed_gap
