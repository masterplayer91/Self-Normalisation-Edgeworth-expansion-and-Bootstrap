import EndpointDamping
import FixedTailIntegral
import FixedPhysicalBands
import Mathlib.Analysis.Calculus.ContDiff.Bounds
noncomputable section
namespace SelfNormalized.FixedEndpoint.Smooth
open Specification Experiments RowCoefficient CutProjection ShiftedInversion FixedDimension MeasureTheory Real Filter Finset Cramer OperatorCylinder
open scoped BigOperators Topology ContDiff
variable {p k n m : ℕ} {q M b ρ L σ : ℝ}
set_option maxHeartbeats 900000

theorem tilt_row {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f g : Ω → ℝ) (mf : Measurable f) (mg : Measurable g) {R c u : ℝ}
    (bd : ∀ᵐ x ∂μ, |f x| ≤ R) (R1 : R ≤ 1) (mean : (∫ x,f x ∂μ) = 0)
    (cp : 0 < c) (un : 0 ≤ u) (u1 : u ≤ 1) (damp : ‖phi μ g‖ ≤ exp (-(c*u))) :
    ‖∫ x,(exp (f x):ℂ)*Complex.exp ((g x:ℂ)*Complex.I) ∂μ‖ ≤
      exp (R^2 - exp (-1) * (c/(1+c)) * u) := by
  let z := fun x => Complex.exp ((g x:ℂ)*Complex.I)
  let E := exp (-1)
  have ep : 0 < E := exp_pos _
  have mz : Measurable z := by unfold z;fun_prop
  have zn (x) : ‖z x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have zi : Integrable z μ := (integrable_const (1:ℝ)).mono' mz.aestronglyMeasurable
    (ae_of_all _ fun x => (zn x).le)
  have fi : Integrable f μ := (integrable_const R).mono' mf.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using bd)
  have ei : Integrable (fun x => exp (f x)) μ := by
    apply (integrable_const (exp 1)).mono' mf.exp.aestronglyMeasurable
    filter_upwards [bd] with x hx
    rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (hx.trans R1))
  have upper : (∫ x,exp (f x) ∂μ) ≤ 1+R^2 := by
    have t := integral_mono_ae ei (fi.add (integrable_const (1+R^2))) (by
      filter_upwards [bd] with x hx
      have a := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hx.trans R1))).2
      change exp (f x) ≤ f x+(1+R^2)
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hx 2,sq_abs (f x)])
    simpa [integral_add fi (integrable_const _),mean,integral_const] using t
  let D := fun x => exp (f x)-E
  have di : Integrable D μ := ei.sub (integrable_const _)
  let d := fun x => (D x:ℂ) * z x
  have ds : ∀ᵐ x ∂μ, ‖d x‖ ≤ D x := by
    filter_upwards [bd] with x hx
    have nn : 0 ≤ D x := sub_nonneg.mpr (exp_le_exp.mpr (by linarith [(abs_le.mp hx).1]))
    rw [show d x=(D x:ℂ)*z x from rfl,norm_mul,zn,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg nn]
  have dh := norm_integral_le_of_norm_le di ds
  have de : (∫ x,D x ∂μ) = (∫ x,exp (f x) ∂μ) - E := by
    unfold D
    rw [integral_sub ei (integrable_const _)]
    simp
  rw [de] at dh
  have i : Integrable d μ := di.mono' (by apply Measurable.aestronglyMeasurable; unfold d D;fun_prop) ds
  have eq (x) : (exp (f x):ℂ)*Complex.exp ((g x:ℂ)*Complex.I) =
      d x + (E:ℂ)*z x := by
    unfold d D z
    push_cast;ring
  simp_rw [eq]
  rw [integral_add i (zi.const_mul _),integral_const_mul]
  apply (norm_add_le ..).trans
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ep]
  have rat : exp (-(c*u)) ≤ 1 - c/(1+c)*u := by
    rw [exp_neg,inv_eq_one_div,div_le_iff₀ (by positivity)]
    have z1 : 0 ≤ 1-c/(1+c)*u := by
      field_simp
      exact div_nonneg (by nlinarith) (by positivity)
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (c*u)) z1)
    field_simp
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg (sq_nonneg c) (mul_nonneg un (sub_nonneg.mpr u1))]
  have d' : ‖∫ x,z x ∂μ‖ ≤ 1-c/(1+c)*u := damp.trans rat
  apply (add_le_add dh (mul_le_mul_of_nonneg_left d' ep.le)).trans
  apply le_trans _ (add_one_le_exp _)
  unfold E; linarith
end SelfNormalized.FixedEndpoint.Smooth
#print axioms SelfNormalized.FixedEndpoint.Smooth.tilt_row
