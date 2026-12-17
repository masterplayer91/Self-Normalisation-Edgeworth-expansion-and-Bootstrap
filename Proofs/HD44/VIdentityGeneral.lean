import HD44.VIdentitySwap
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

def partialInverse (μ : Measure Ω) (D : Set Ω) (Y : Ω → Vec p)
    (θ x : Vec p) (I : Finset (Fin p)) (σ : ℝ) (v : I → ℝ) :=
  prefactor I θ x σ v * ∫ w in D, inside I θ (Y w) v ∂μ

theorem inversion_integral (μ : Measure Ω) [IsFiniteMeasure μ]
    (ym : ∀ j, Measurable fun w => Y w j)
    (dm : MeasurableSet D) (yb : ∃ B,∀ w ∈ D,∀ j, |Y w j| ≤ B)
    (ht : On θ I) (x : Vec p) (sp : 0 < σ) :
    Integrable (partialInverse μ D Y θ x I σ) ∧
    (∫ v,partialInverse μ D Y θ x I σ v) =
      (((2*Real.pi)^I.card * (∫ w in D,∏ j : I,normalDensity σ (Y w j - x j) ∂μ) : ℝ) : ℂ) := by
  have i := wavePair_int (μ:=μ) ym dm yb I θ x sp
  have eq : partialInverse μ D Y θ x I σ =
      fun v => ∫ w in D, wavePair I θ x σ Y v w ∂μ := by
    funext v
    unfold wavePair
    rw [integral_const_mul]
    rfl
  rw [eq]
  refine ⟨i.integral_prod_left,?_⟩
  rw [integral_integral_swap i]
  unfold wavePair
  simp_rw [product_inverse ht x _ sp,integral_complex_ofReal,integral_const_mul]

theorem remove_factor {α β : ℂ} {r : ℝ} (rp : 1 ≤ r)
    (h : ‖(r:ℂ)*α - β‖ ≤ R) :
    ‖α - β / (r:ℂ)‖ ≤ R := by
  have rz := (zero_lt_one.trans_le rp).ne'
  have e : α - β / (r:ℂ) = ((r:ℂ)*α - β) / (r:ℂ) := by
    rw [sub_div,mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr rz)]
  rw [e,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (zero_lt_one.trans_le rp)]
  exact (div_le_self (norm_nonneg _) rp).trans h

end HD44.Six.Osc.Retain
