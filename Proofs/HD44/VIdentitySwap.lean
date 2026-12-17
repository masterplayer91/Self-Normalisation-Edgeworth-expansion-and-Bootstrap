import HD44.DensityIdentity
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (prefactor inside pair On gau gau_int pre_meas extend_meas extendI
  len product_inverse outside outside_meas normalDensity)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {B G σ c₀ R : ℝ}
variable {P Q : RowLaw p} {θ s x : Vec p} {I : Finset (Fin p)}


variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
  {Y : Ω → Vec p} {D : Set Ω}

def wavePair (I : Finset (Fin p)) (θ x : Vec p) (σ : ℝ)
    (Y : Ω → Vec p) (v : I → ℝ) (w : Ω) :=
  prefactor I θ x σ v * inside I θ (Y w) v

theorem real_wave_int (ym : ∀ j, Measurable fun w => Y w j)
    (dm : MeasurableSet D) (yb : ∃ B,∀ w ∈ D,∀ j, |Y w j| ≤ B) (θ : Vec p) :
    IntegrableOn (fun w => exp (∑ j,θ j*Y w j)) D μ := by
  obtain ⟨B,b⟩ := yb
  apply (integrable_const (μ:=μ.restrict D) (exp (∑ j,|θ j| * B))).mono'
  · exact ((Finset.measurable_sum _ fun j _ => measurable_const.mul (ym j)).exp).aestronglyMeasurable
  filter_upwards [ae_restrict_mem dm] with w hw
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  apply sum_le_sum
  intro j _
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (b w hw j) (abs_nonneg _))

theorem wavePair_int (ym : ∀ j, Measurable fun w => Y w j)
    (dm : MeasurableSet D) (yb : ∃ B,∀ w ∈ D,∀ j, |Y w j| ≤ B)
    (I : Finset (Fin p)) (θ x : Vec p) (sp : 0 < σ) :
    Integrable (Function.uncurry (wavePair I θ x σ Y)) (volume.prod (μ.restrict D)) := by
  let c := exp (-(∑ j,θ j*x j)+σ^2/2*(∑ j,θ j^2))
  have h := ((gau_int I sp).const_mul c).mul_prod (real_wave_int (μ:=μ) ym dm yb θ)
  have mp := pre_meas I θ x σ
  have e := extend_meas I
  apply Integrable.mono' h
  · exact (Measurable.stronglyMeasurable
      (by unfold Function.uncurry wavePair inside Uniform.Cubic.pair; fun_prop)).aestronglyMeasurable
  filter_upwards with z
  rcases z with ⟨v,w⟩
  change ‖prefactor I θ x σ v * inside I θ (Y w) v‖ ≤
    c * gau σ I v * exp (∑ j,θ j*Y w j)
  rw [norm_mul,prefactor,inside,Complex.norm_exp,Complex.norm_exp]
  simp only [Uniform.Cubic.pair,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,Complex.I_im,
    Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  unfold c gau
  rw [←exp_add,exp_le_exp]
  linarith only [mul_nonneg (sq_nonneg σ) (sq_nonneg (len I v))]

end HD44.Six.Osc.Retain
