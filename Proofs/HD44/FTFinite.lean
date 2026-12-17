import HD44.RankMeas
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Window
open Mill
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f w : Ω → ℝ}

theorem transform_meas (μ : Measure Ω) [IsProbabilityMeasure μ] (mf : Measurable f)
    (bw : BD w) : StronglyMeasurable (FT μ f w) := by
  have mw := bw.m
  apply StronglyMeasurable.integral_prod_right (ν:=μ)
    (f:=fun (t:ℝ) x => (w x : ℂ)*wave (t*f x))
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry wave; fun_prop

theorem integrand_finite (μ : Measure Ω) [IsProbabilityMeasure μ] (mf : Measurable f)
    (bw : BD w) (rp : 0 < r) : Integrable (integrand (FT μ f w) r) := by
  obtain ⟨B,bn,h⟩ := bw.cap
  have g := (integrable_gaussianPDFReal 0 1).comp_mul_left' rp.ne'
  have i := (transform_meas μ mf bw).norm
  apply (g.mul_const B).mono'
  · exact (g.aestronglyMeasurable.mul i.aestronglyMeasurable)
  filter_upwards with z
  have b : ‖FT μ f w z‖ ≤ B := by
    apply (norm_integral_le_integral_norm _).trans
    have m := bw.m
    have a := complex_bdd (μ:=μ) (f:=fun x => (w x : ℂ)*wave (z*f x)) (C:=B)
      (by unfold wave;fun_prop)
      (by intro x;simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs];exact h _)
    have e := integral_mono a.norm (integrable_const B) (by
      intro x;simp only [norm_mul,wave_norm,mul_one,Complex.norm_real,Real.norm_eq_abs];exact h _)
    simpa using e
  unfold integrand
  have nn := gaussianPDFReal_nonneg 0 1 (r*z)
  rw [Real.norm_of_nonneg (mul_nonneg nn (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_left b nn

end Window
end HD44.Six
