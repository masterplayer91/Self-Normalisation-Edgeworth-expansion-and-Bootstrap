import SelfNormalized.Section833Bounds
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


structure Model (μ : Measure α) (Q C U : α → ℝ) (K : ℝ) : Prop where
  qm : Measurable Q
  cm : Measurable C
  um : Measurable U
  dom : ∀ x, Bound (Q x) (C x) (U x)
  ui : Integrable U μ
  avg : (∫ x, U x ∂μ) ≤ K

def center (μ : Measure α) (f : α → ℝ) (x : α) := f x - ∫ t, f t ∂μ
def approx (Q C U : α → ℝ) (d : ℝ) (x : α) := row d (Q x) (C x) (U x)
def original (Q C : α → ℝ) (d : ℝ) (x : α) := Q x + d*C x

/-- The four inputs of Motion.Score, stated independently of the
earlier project's large import graph. -/
structure HasScore (μ : Measure α) (h : α → ℝ) (L : ℝ) : Prop where
  meas : Measurable h
  int : Integrable h μ
  zero : (∫ x, h x ∂μ) = 0
  second : Integrable (fun x => h x ^ 2) μ
  est : (∫ x, h x ^ 2 ∂μ) ≤ L

variable {Q C U : α → ℝ} [IsProbabilityMeasure μ]

theorem square_to_int {f : α → ℝ} (fm : Measurable f)
    (fi : Integrable (fun x => f x^2) μ) : Integrable f μ := by
  refine ((integrable_const (1:ℝ)).add fi).mono' fm.aestronglyMeasurable ?_
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  change |f x| ≤ 1+f x^2
  nlinarith only [sq_nonneg (|f x|-1),sq_abs (f x),sq_nonneg (f x)]

theorem variance {f : α → ℝ} (fm : Measurable f)
    (fi : Integrable (fun x => f x^2) μ) (e : (∫ x, f x^2 ∂μ) ≤ K) :
    HasScore μ (center μ f) K := by
  let m := ∫ x, f x ∂μ
  have i := square_to_int fm fi
  have h : Integrable (fun x => f x^2 - 2*m*f x) μ := fi.sub (i.const_mul _)
  have identity (x : α) : center μ f x ^ 2 = (f x^2 - 2*m*f x)+m^2 := by
    change (f x - m)^2 = _
    ring
  refine ⟨fm.sub measurable_const,i.sub (integrable_const _),?_,?_,?_⟩
  · unfold center
    rw [integral_sub i (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul,sub_self]
  · simp_rw [identity]
    exact h.add (integrable_const _)
  simp_rw [identity]
  rw [integral_add h (integrable_const _),integral_sub fi (i.const_mul _),
    integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
  change (∫ x, f x^2 ∂μ) - 2*m*m + m^2 ≤ K
  linarith only [e,sq_nonneg m]

namespace Model

theorem approx_meas (h : Model μ Q C U K) (d : ℝ) :
    Measurable (approx Q C U d) := by
  have g : Measurable (fun x => localC d (C x) (U x)) := by
    unfold localC
    exact Measurable.ite (measurableSet_le (measurable_const.mul h.um) measurable_const)
      h.cm measurable_const
  exact h.qm.add (measurable_const.mul g)

theorem score (h : Model μ Q C U K) (d : ℝ) :
    HasScore μ (center μ (approx Q C U d)) (4*K) := by
  have g := h.approx_meas d
  have i := h.ui.const_mul (4:ℝ)
  have a (x) : approx Q C U d x ^ 2 ≤ 4*U x := (h.dom x).row_sq d
  have j : Integrable (fun x => approx Q C U d x ^ 2) μ := by
    refine i.mono' (g.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact a x
  refine variance g j ((integral_mono j i a).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left h.avg (by norm_num)

#print axioms score
end Model

end OrdinaryWildThreeHalves.Calibration
