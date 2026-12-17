import SelfNormalized.Section833Block
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {P : ProbabilityMeasure α} {L v : α → ℝ} {A a : ℝ}
variable {F : Forms ι α} {m : (Fin n → α) → α}

def widthPrice (n : ℕ) (M A a τ d : ℝ) :=
  4*secondPrice n (1+M) A a + (2*(17+9*|τ|)*d^2)*(exp (2*A)*(6*M+M))

/-- General block size and tilt. Taking v = 0 gives the original measure.
All coordinates may be dependent. -/
theorem tilted_width [NeZero n] (mp : MeanMap F L m) (mh : F.Marginal (P:Measure α) M)
    (h : Centered F (P:Measure α)) (mn : 0 ≤ M)
    (pl : Projection (P:Measure α) L M) (li : Integrable L (P:Measure α))
    (lz : (∫ v, L v ∂(P:Measure α)) = 0)
    (vm : Measurable v) (v₂ : Integrable (fun x => v x^2) (P : Measure α))
    (vb : (∫ x, v x^2 ∂(P : Measure α)) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ A) (τ d : ℝ) :
    let Q := rowTilt P (fun x => a*v x) (measurable_const.mul vm) cap
    Integrable (F.meanWidth L τ d m) (sample Q n) ∧
    (∫ x, F.meanWidth L τ d m x ∂sample Q n) ≤ widthPrice n M A a τ d := by
  intro Q
  let ν := sample Q n
  let U := expandedU F.envelope L
  let R := 2*(17+9*|τ|)*d^2
  have rn : 0 ≤ R := by unfold R;positivity
  have e := (F.model mh mn).augment pl τ d
  obtain ⟨i,k⟩ := gram_width mp mh h mn vm v₂ vb cap
  have lc : Integrable (fun x => L (m x)^2) ν ∧
      (∫ x, L (m x)^2 ∂ν) ≤ secondPrice n (1+M) A a := by
    simp_rw [mp.fl]
    exact tilted_feature (from_fourth pl li lz) vm v₂ vb cap
  have ec : Integrable (empirical U) ν ∧
      (∫ x, empirical U x ∂ν) ≤ exp (2*A)*(6*M+M) :=
    tilted_average (measurable_const.mul vm) cap e.um e.ui (fun y => (e.dom y).nonneg) e.avg
  have il : Integrable (fun x => F.meanCost (m x)+L (m x)^2) ν := i.add lc.1
  refine ⟨il.add (ec.1.const_mul R),?_⟩
  change (∫ x, (F.meanCost (m x)+L (m x)^2) + R*empirical U x ∂ν) ≤ _
  rw [integral_add il (ec.1.const_mul R),integral_add i lc.1,integral_const_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left ec.2 rn)
  exact (add_le_add k lc.2).trans_eq (by ring)

theorem tilted_mark [NeZero n] (mh : F.Marginal (P:Measure α) M) (mn : 0 ≤ M)
    (pl : Projection (P:Measure α) L M)
    (vm : Measurable v) (v₂ : Integrable (fun x => v x^2) (P : Measure α))
    (vb : (∫ x, v x^2 ∂(P : Measure α)) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ A) (τ d : ℝ) :
    let Q := rowTilt P (fun x => a*v x) (measurable_const.mul vm) cap
    let H := scoreFn (P:Measure α) τ d F.quad F.cube F.envelope L
    Integrable (fun x => empirical H x^2) (sample Q n) ∧
    (∫ x, empirical H x^2 ∂sample Q n) ≤ secondPrice n ((factor τ)^2*(4*(6*M+M))) A a :=
  tilted_feature ((F.model mh mn).aug_score pl τ d) vm v₂ vb cap

#print axioms tilted_width
#print axioms tilted_mark

end OrdinaryWildThreeHalves.Calibration
