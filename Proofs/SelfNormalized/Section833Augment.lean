import SelfNormalized.Section833Polynomial
import SelfNormalized.Section833Shift
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable {Q C U L : α → ℝ}
def normalizedQ (τ : ℝ) (Q : α → ℝ) (x : α) := Q x / factor τ
def normalizedC (τ d : ℝ) (Q C L : α → ℝ) (x : α) :=
  adjusted τ d (Q x) (C x) (L x)
def expandedU (U L : α → ℝ) (x : α) := U x+(L x)^4

def mark (τ d : ℝ) (Q C U L : α → ℝ) :=
  approx (normalizedQ τ Q) (normalizedC τ d Q C L) (expandedU U L) d
def lead (d : ℝ) (Q C L : α → ℝ) (x : α) :=
  Q x+d*(C x+L x*Q x)
def raw (τ d : ℝ) (Q C L : α → ℝ) (x : α) :=
  poly τ d (Q x) (C x) (L x)
def scoreFn (μ : Measure α) (τ d : ℝ) (Q C U L : α → ℝ) (x : α) :=
  factor τ * center μ (mark τ d Q C U L) x

structure Projection (μ : Measure α) (L : α → ℝ) (M : ℝ) : Prop where
  meas : Measurable L
  int : Integrable (fun x => L x ^ 4) μ
  bound : (∫ x, L x ^ 4 ∂μ) ≤ M

theorem Model.augment (h : Model μ Q C U K) (g : Projection μ L M) (τ d : ℝ) :
    Model μ (normalizedQ τ Q) (normalizedC τ d Q C L) (expandedU U L) (K+M) := by
  refine ⟨h.qm.div_const _,?_,h.um.add (g.meas.pow_const 4),
    fun x => (h.dom x).augmented τ d _,h.ui.add g.int,?_⟩
  · have w : Measurable (fun x => clip (d*L x)) := by
      have b : Measurable (fun x => d*L x) := measurable_const.mul g.meas
      exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp b) measurable_const) b measurable_const
    exact ((h.cm.add (g.meas.mul h.qm)).add
      ((measurable_const.mul w).mul h.cm)).div_const _
  unfold expandedU
  rw [integral_add h.ui g.int]
  exact add_le_add h.avg g.bound

variable [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem HasScore.scale {h : α → ℝ} (t : ℝ) (v : HasScore μ h K) :
    HasScore μ (fun x => t*h x) (t^2*K) := by
  refine ⟨measurable_const.mul v.meas,v.int.const_mul _,?_,?_,?_⟩
  · rw [integral_const_mul,v.zero,mul_zero]
  · simp_rw [mul_pow];exact v.second.const_mul _
  simp_rw [mul_pow]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left v.est (sq_nonneg _)

theorem Model.aug_score (h : Model μ Q C U K) (g : Projection μ L M) (τ d : ℝ) :
    HasScore μ (scoreFn μ τ d Q C U L) ((factor τ)^2*(4*(K+M))) :=
  ((h.augment g τ d).score d).scale _

theorem Model.aug_bias (h : Model μ Q C U K) (g : Projection μ L M) (τ d : ℝ) :
    Integrable (lead d Q C L) μ ∧
    |(∫ x, lead d Q C L x ∂μ)-factor τ*(∫ x, mark τ d Q C U L x ∂μ)| ≤
      (factor τ + |τ|)*d^2*(K+M) := by
  let f := mark τ d Q C U L
  let e := fun x => lead d Q C L x - factor τ * f x
  let b := (factor τ + |τ|)*d^2
  have bn : 0 ≤ b := mul_nonneg (add_nonneg (factor_pos τ).le (abs_nonneg _)) (sq_nonneg _)
  have a := h.augment g τ d
  have fi : Integrable f μ := (a.score d).parent
  have fm : Measurable f := a.approx_meas d
  have em : Measurable e := (h.qm.add (measurable_const.mul
    (h.cm.add (g.meas.mul h.qm)))).sub (measurable_const.mul fm)
  have est (x) : |e x| ≤ b*expandedU U L x := (h.dom x).centering τ d (L x)
  have j := a.ui.const_mul b
  have ei : Integrable e μ := by
    refine j.mono' em.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact est x
  have i : Integrable (lead d Q C L) μ := by
    have id : lead d Q C L = fun x => e x + factor τ*f x := by funext; simp [e]
    rw [id]
    exact ei.add (fi.const_mul _)
  refine ⟨i,?_⟩
  change |(∫ x, lead d Q C L x ∂μ)-factor τ*(∫ x, f x ∂μ)| ≤ _
  rw [←integral_const_mul,←integral_sub i (fi.const_mul _)]
  refine abs_integral_le_integral_abs.trans ((integral_mono ei.abs j est).trans ?_)
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left a.avg bn

#print axioms Model.aug_score
#print axioms Model.aug_bias

end OrdinaryWildThreeHalves.Calibration
