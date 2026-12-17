import SelfNormalized.Section833Mark
import SelfNormalized.Section833Forms
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


variable [IsProbabilityMeasure μ] {Q C U : α → ℝ}

omit [IsProbabilityMeasure μ] in
theorem Forms.model (F : Forms ι α) (h : F.Marginal μ M) (mn : 0 ≤ M) :
    Model μ F.quad F.cube F.envelope (6*M) := by
  obtain ⟨i,e⟩ := F.average h mn
  refine ⟨?_,?_,?_,F.bounded,i,e⟩
  · exact Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul ((h.mx j).mul (h.my j)))
  · exact Finset.measurable_sum _ (fun j _ =>
      measurable_const.mul (((h.mx j).mul (h.my j)).mul (h.mz j)))
  exact Finset.measurable_sum _ (fun j _ => measurable_const.mul
    ((((h.mx j).pow_const 4).add ((h.my j).pow_const 4)).add ((h.mz j).pow_const 4)))

theorem Model.covariance (h : Model μ Q C U K) (d : ℝ) (X : α → ℝ)
    (xm : Measurable X) (xi : Integrable X μ) (xz : (∫ x, X x ∂μ) = 0)
    (x4 : Integrable (fun x => X x ^ 4) μ) (xb : (∫ x, X x ^ 4 ∂μ) ≤ M) :
    let H := center μ (approx Q C U d)
    Integrable (fun x => X x * (H x - Q x)) μ ∧
    |∫ x, X x * (H x - Q x) ∂μ| ≤ |d| * (K+M) := by
  intro H
  let g := fun x => X x * (approx Q C U d x - Q x)
  let a := ∫ x, approx Q C U d x ∂μ
  have m : Measurable g := xm.mul ((h.approx_meas d).sub h.qm)
  have b (x) : |g x| ≤ |d| * (U x + X x ^ 4) := (h.dom x).linear_mixed (X x) d
  have i : Integrable (fun x => U x + X x ^ 4) μ := h.ui.add x4
  have gi : Integrable g μ := by
    refine (i.const_mul |d|).mono' m.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    exact b x
  have eq (x) : X x * (H x - Q x) = g x - X x * a := by
    change X x * (approx Q C U d x - a - Q x) = X x * (approx Q C U d x - Q x) - X x*a
    ring
  simp_rw [eq]
  refine ⟨gi.sub (xi.mul_const _),?_⟩
  rw [integral_sub gi (xi.mul_const _),integral_mul_const,xz,zero_mul,sub_zero]
  refine abs_integral_le_integral_abs.trans
    ((integral_mono gi.abs (i.const_mul |d|) b).trans ?_)
  rw [integral_const_mul,integral_add h.ui x4]
  exact mul_le_mul_of_nonneg_left (add_le_add h.avg xb) (abs_nonneg d)

#print axioms Model.covariance

end OrdinaryWildThreeHalves.Calibration
