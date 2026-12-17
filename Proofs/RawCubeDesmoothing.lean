import RawCubeFourthMoment
import AnyBandDensity

open MeasureTheory Real Set Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification
variable {Ω:Type*} [MeasurableSpace Ω]

/-- Real.sqrt is one-half Hölder on the whole real line, including the
negative square-coordinate values that a smoothing perturbation can generate. -/
theorem sqrt_sub_control (x y : ℝ) : |sqrt x-sqrt y| ≤ sqrt |x-y| := by
  have aux {a b:ℝ} (ord:b≤a) : sqrt a-sqrt b≤sqrt (a-b) := by
    by_cases bp:0≤b
    · have ap:=bp.trans ord
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith only [Real.sq_sqrt ap,Real.sq_sqrt bp,
        mul_nonneg (sqrt_nonneg b) (sub_nonneg.mpr (sqrt_le_sqrt ord))]
    · have bz : sqrt b=0 := sqrt_eq_zero_of_nonpos (le_of_not_ge bp)
      rw [bz,sub_zero]; apply sqrt_le_sqrt; linarith
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr (sqrt_le_sqrt h)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub,neg_sub]
    exact aux h
  · rw [abs_of_nonneg (sub_nonneg.mpr (sqrt_le_sqrt h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact aux h

def cubeFace (t : ℝ) (u s : ℝ) (side : Bool) : ℝ :=
  (if side then u else -u) - t*sqrt s

def liftedCube {p : ℕ} (t : ℝ) (u s : Vec p) : Prop :=
  ∀j b, cubeFace t (u j) (s j) b ≤ 0

private theorem face_move {u v s s' t d:ℝ} (d0:0≤d) (du:|u-v|≤d) (ds:|s-s'|≤d)
    (b:Bool) : |cubeFace t u s b-cubeFace t v s' b|≤d+|t| *sqrt d := by
  have es:=mul_le_mul_of_nonneg_left ((sqrt_sub_control s s').trans (sqrt_le_sqrt ds)) (abs_nonneg t)
  have en : |(if b then u else -u) - (if b then v else -v)|≤d := by
    cases b
    · change |-u - -v|≤d
      simpa only [show -u - -v= -(u-v) by ring,abs_neg] using du
    · exact du
  unfold cubeFace
  rw [show (if b then u else -u)-t*sqrt s-((if b then v else -v)-t*sqrt s') =
    ((if b then u else -u)-(if b then v else -v))-t*(sqrt s-sqrt s') by ring]
  exact (abs_sub ..).trans (add_le_add en (by simpa only [abs_mul] using es))

/-- De-smooth the true curved cube in a coupling of numerator and scatter.
Only the smoothed scalar face masses are required. The error d+|t|√d holds
uniformly in the scatter, including values near zero. -/
theorem raw_cube_coupling {p : ℕ} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U S V T : Ω → Vec p) (t : ℝ) (bad : Set Ω) {d A:ℝ} (d0:0≤d)
    (close : ∀x∉bad,∀j,|U x j-V x j|≤d ∧ |S x j-T x j|≤d)
    (shell : ∀j b,μ.real {x | |cubeFace t (V x j) (T x j) b|≤d+|t| *sqrt d}≤A) :
    |μ.real {x | liftedCube t (U x) (S x)}-μ.real {x | liftedCube t (V x) (T x)}|
      ≤ μ.real bad+(p:ℝ)*2*A := by
  let D:=d+|t| *sqrt d
  let B:=fun i:Fin p×Bool=>{x| |cubeFace t (V x i.1) (T x i.1) i.2| ≤D}
  let L:={x|liftedCube t (U x) (S x)}
  let R:={x|liftedCube t (V x) (T x)}
  have X : μ.real (⋃i,B i)≤(p:ℝ)*2*A := by
    apply (measureReal_iUnion_fintype_le _).trans
    have z:=Finset.sum_le_sum (s:=univ) (fun (i:Fin p×Bool) _=>shell i.1 i.2)
    simpa only [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat,B,D] using z
  have same (x:Ω) (nb:x∉bad) (bb:x∉⋃i,B i): x∈L ↔ x∈R := by
    have no (j:Fin p) (b:Bool) : D < |cubeFace t (V x j) (T x j) b| :=
      lt_of_not_ge (fun hb=>bb (mem_iUnion.mpr ⟨(j,b),hb⟩))
    have face (j:Fin p) (b:Bool) : cubeFace t (U x j) (S x j) b≤0 ↔ cubeFace t (V x j) (T x j) b≤0 := by
      let u:=cubeFace t (U x j) (S x j) b
      let v:=cubeFace t (V x j) (T x j) b
      have near:|u-v|≤D:=face_move d0 (close x nb j).1 (close x nb j).2 b
      have far:D < |v|:=no j b
      change u≤0 ↔ v≤0
      rcases le_or_gt v 0 with h|h
      · rw [abs_of_nonpos h] at far
        exact iff_of_true (by linarith only [far,(abs_le.mp near).2]) h
      · rw [abs_of_pos h] at far
        exact iff_of_false (by intro k;linarith only [k,far,(abs_le.mp near).1]) (not_le.mpr h)
    exact forall_congr' (fun j=>forall_congr' (face j))
  have inc : ∀(E F:Set Ω),(∀x,x∉bad→x∉⋃i,B i→x∈E→x∈F) →
      μ.real E ≤ μ.real F+(μ.real bad+(p:ℝ)*2*A) := by
    intro E F h
    have sub : E⊆F∪(bad∪⋃i,B i) := by
      intro x hx
      by_cases nb:x∈bad
      · exact Or.inr (Or.inl nb)
      by_cases bb:x∈⋃i,B i
      · exact Or.inr (Or.inr bb)
      exact Or.inl (h x nb bb hx)
    exact (measureReal_mono sub).trans ((measureReal_union_le ..).trans
      (add_le_add_left ((measureReal_union_le ..).trans (add_le_add_left X _)) _))
  have le:=inc L R (fun x b z=>(same x b z).mp)
  have ge:=inc R L (fun x b z=>(same x b z).mpr)
  change |μ.real L-μ.real R|≤_
  exact abs_le.mpr ⟨by linarith only [ge],by linarith only [le]⟩

/-- A uniform translation derivative controls the closed two-sided strip
without an atomlessness assumption on the original law. -/
theorem face_shell_from_lipschitz (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω→ℝ) (my : Measurable Y) {D K : ℝ} (dp : 0 < D)
    (lip : ∀u v:ℝ, |μ.real {x|Y x≤u}-μ.real {x|Y x≤v}|≤K*|u-v|) :
    μ.real {x| |Y x|≤D} ≤ 3*K*D := by
  let L:={x|Y x≤ -2*D}
  let U:={x|Y x≤D}
  have sub:L⊆U:=by
    intro x hx
    change Y x ≤ -2*D at hx
    change Y x ≤ D
    linarith
  have cut:{x| |Y x|≤D}⊆U\L:=by
    intro x hx
    change |Y x|≤D at hx
    exact ⟨(abs_le.mp hx).2,fun h=>by change Y x≤ -2*D at h;linarith only [h,dp,(abs_le.mp hx).1]⟩
  have lb:=lip D (-2*D)
  change |μ.real U-μ.real L|≤_ at lb
  rw [abs_of_nonneg (show 0≤D- -2*D by linarith)] at lb
  exact (measureReal_mono cut).trans (by
    rw [measureReal_diff sub (measurableSet_le my measurable_const)]
    exact (le_abs_self _).trans (lb.trans_eq (by ring)))

/-- Absolute maxima at their *actual* denominators equal the lifted
two-coordinate event, including rows with a zero denominator. -/
theorem physical_lifted_cube {p n:ℕ} [NeZero p] (x:Rows n p) {h t:ℝ}
    (hp:0<h) (tp:0≤t) :
    maximum .absolute x ≤ t ↔ liftedCube t
      (fun j=>h*∑i,x i j) (fun j=>h^2*∑i,(x i j)^2) := by
  rw [maximum_le_iff]
  have face (j:Fin p) : coordScore .absolute (component x j)≤t ↔
      ∀b,cubeFace t (h*∑i,x i j) (h^2*∑i,(x i j)^2) b≤0 := by
    let v:=∑i,x i j
    let s:=∑i,(x i j)^2
    have s0:0≤s:=sum_nonneg (fun _ _=>sq_nonneg _)
    have rt:sqrt (h^2*s)=h*sqrt s:=by rw [sqrt_mul (sq_nonneg _),sqrt_sq hp.le]
    change |v/sqrt s|≤t ↔ ∀b,cubeFace t (h*v) (h^2*s) b≤0
    have base : |v/sqrt s|≤t ↔ |v|≤t*sqrt s := by
      by_cases sp:0<s
      · rw [abs_div,abs_of_pos (sqrt_pos.mpr sp),div_le_iff₀ (sqrt_pos.mpr sp)]
      · have sz:s=0:=le_antisymm (le_of_not_gt sp) s0
        have zero(i:Fin n):x i j=0:=by
          have u:(x i j)^2≤s:=single_le_sum (fun i _=>sq_nonneg (x i j)) (mem_univ i)
          nlinarith only [u,sz,sq_nonneg (x i j)]
        have vz:v=0:=sum_eq_zero (fun i _=>zero i)
        simp [sz,vz,tp]
    rw [base]
    have val (b:Bool):cubeFace t (h*v) (h^2*s) b=((if b then h*v else -(h*v))-t*(h*sqrt s)) := by simp [cubeFace,rt]
    simp_rw [val]
    constructor
    · intro hb b
      obtain ⟨l,r⟩:=abs_le.mp hb
      cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
      · nlinarith only [mul_le_mul_of_nonneg_left l hp.le]
      · nlinarith only [mul_le_mul_of_nonneg_left r hp.le]
    · intro hb
      have pos:=hb true
      have neg:=hb false
      simp only [Bool.false_eq_true,↓reduceIte] at pos neg
      refine abs_le.mpr ⟨(mul_le_mul_iff_of_pos_left hp).mp ?_,(mul_le_mul_iff_of_pos_left hp).mp ?_⟩ <;> linarith only [pos,neg]
  exact forall_congr' face

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.physical_lifted_cube
#print axioms SelfNormalized.EmpiricalPrepivot.face_shell_from_lipschitz
#print axioms SelfNormalized.EmpiricalPrepivot.raw_cube_coupling
