import HD44.UChangeTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C G W : ℝ}
variable {P Q : RowLaw p} {θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}

theorem young_exp (a b : ℝ) : 2 * exp a ≤ exp (-b)*exp (2*a) + exp b := by
  apply le_of_mul_le_mul_right _ (exp_pos b)
  rw [add_mul,mul_right_comm (exp (-b)),←exp_add,neg_add_cancel,exp_zero,one_mul,
    two_mul a,exp_add]
  linarith only [sq_nonneg (exp a - exp b)]

/-- A weighted Cauchy inequality, stated on arbitrary sets via the
measurable envelope under the original law. -/
theorem tilt_cauchy (bg : BD g) (D : Set Ω) (b : ℝ) :
    2 * (Z μ g * (μ.tilted g).real D) ≤
      exp (-b) * Z μ (fun x => 2*g x) + μ.real D * exp b := by
  let U := toMeasurable μ D
  have um : MeasurableSet U := measurableSet_toMeasurable _ _
  have us : D ⊆ U := subset_toMeasurable μ D
  have ue : μ.real D = μ.real U := by
    unfold Measure.real U
    rw [measure_toMeasurable]
  have h := Uniform.Cubic.remove_density (μ:=μ) bg (U.indicator (1 : Ω → ℝ))
  haveI : IsProbabilityMeasure (μ.tilted g) := isProbabilityMeasure_tilted (bg.ex.int μ)
  rw [integral_indicator_one um,smul_eq_mul] at h
  have zp : 0 ≤ Z μ g := (integral_exp_pos (bg.ex.int μ)).le
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (measureReal_mono us) zp) (by norm_num : (0:ℝ) ≤ 2)) ?_
  have i : Integrable (fun x => exp (g x) • U.indicator (1 : Ω → ℝ) x) μ := by
    simp_rw [smul_eq_mul]
    refine (bg.ex.int μ).mono' ((bg.ex.m).mul (measurable_one.indicator um)).aestronglyMeasurable ?_
    filter_upwards with x
    by_cases hx : x ∈ U <;> simp [hx,abs_of_pos (exp_pos _),(exp_pos _).le]
  have e (x : Ω) : 2 * (exp (g x) • U.indicator (1 : Ω → ℝ) x) ≤
      exp (-b)*exp (2*g x) + U.indicator (fun _ => exp b) x := by
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,Pi.one_apply,smul_eq_mul,mul_one]
      exact young_exp _ _
    · simp [hx];positivity
  have j := (((BD.const 2).mul bg).ex.int μ).const_mul (exp (-b))
  have k := (integrable_const (μ:=μ) (exp b)).indicator um
  rw [h,ue,← integral_const_mul]
  refine (integral_mono (i.const_mul 2) (j.add k) e).trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add j k,integral_const_mul,integral_indicator_const _ um,smul_eq_mul]
  rfl

end HD44.Six.Osc.Retain
