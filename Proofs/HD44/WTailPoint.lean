import HD44.WTailTilt
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι] {l : Labels ι p} {a : Fin p → ι → ℝ}
variable {x : I → ℝ}

def spatialCost (K B : ℝ) := 1 + mgfCost K 1 B + (2*√Real.pi+2)

/-- The selected twist is admissible for the fitted transform envelope
at every nonzero spatial point, independently of the smoothing width. -/
theorem fitted_spatial_point (hv : ν = W₁ ∨ ν = W₂) (reg : Regular P M Y)
    (law : spectralBounds P κ K) (bp : 0 < B) (kn : 0 ≤ K)
    (size : (I.card:ℝ) ≤ Dsize n p) (sp : 0 < σ) (su : σ ≤ 1) (low : 1 ≤ σ*(n:ℝ)^2)
    (l : Labels ι p) (ca : ∀ j, ∑ i, |a j i| ≤ B) (u : I → Bool)
    (x : I → ℝ) (lp : 0 < len I x) :
    |fittedDensity Y l a ν I σ u x| ≤
      exp (spatialCost K B*((I.card:ℝ)*Dsize n p) - √(I.card:ℝ)*√(Dsize n p)*len I x) := by
  obtain ⟨θ,ht,tp,tx⟩ := spatial_tilt n lp
  let s := selectSigns I u
  let d := (I.card:ℝ)*Dsize n p
  let r := √(I.card:ℝ)*√(Dsize n p)*len I x
  let C := exp ((1+mgfCost K 1 B)*d-r)
  have cn : 0 ≤ C := (exp_pos _).le
  have pt (v : I → ℝ) :
      ‖Uniform.Cubic.inversion Y l a s θ (extendI I x) ν I σ v‖ ≤ C * gau σ I v := by
    rw [Uniform.Cubic.inversion,norm_mul]
    have t := transform_envelope hv reg law bp zero_le_one kn size
      (select_abs I u) ht tp.le l ca v
    refine (mul_le_mul (spatial_prefactor sp su tp.le tx v) t (norm_nonneg _)
      (mul_nonneg (exp_pos _).le (exp_pos _).le)).trans_eq ?_
    unfold C d r
    rw [mul_right_comm,←exp_add]
    congr 2
    ring
  obtain ⟨ig,base⟩ := gau_volume I sp low
  have est := norm_integral_le_of_norm_le (ig.const_mul C) (Eventually.of_forall pt)
  rw [(density_identity hv Y l a s (extendI I x) ht sp).2,Complex.norm_real,
    Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ (2*Real.pi)^I.card by positivity),
    integral_const_mul] at est
  have hi : 1 ≤ (2*Real.pi)^I.card := one_le_pow₀ (by linarith [Real.two_le_pi])
  refine ((le_mul_of_one_le_left (abs_nonneg _) hi).trans
    (est.trans (mul_le_mul_of_nonneg_left base cn))).trans_eq ?_
  unfold C d r spatialCost
  rw [←exp_add]
  congr 1
  ring

end HD44.Six.Counts.SparseRank.Tiles
