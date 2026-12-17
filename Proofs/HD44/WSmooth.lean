import HD44.WSmoothCore
import HD44.WLower
import HD44.WPre
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On scaleB)
open Wild45 (W₁ W₂)
set_option maxHeartbeats 2200000
variable {M κ K L B H : ℝ}

/-- Desmoothing at the saddle has a uniform exponential price per coordinate.
The price is independent of the blur parameter and both dimensions. -/
theorem uniform_smoothing (mn : 0 ≤ M) (kp : 0 < κ) (kn : 0 ≤ K)
    (ln : 0 ≤ L) (bn : 0 ≤ B) (hn : 0 ≤ H) (T : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p) (Y : Rows n p), standardRows P → spectralBounds P κ K → Mill.design P M Y →
    ∀ ν, (ν = W₁ ∨ ν = W₂) →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ θ s : Vec p, On θ I → ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) → (∀ j, |s j| = 1) →
    ∀ q t : ℝ, (∀ j,∑ i, |coefficients n (chart Y q t) j i| ≤ B) →
    Location n p q T → ∀ j₀, 1 ≤ j₀ →
    (scaleB n p I.card j₀ q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1 →
    ∀ x, Through Y I s θ x → ∀ c₀ : ℝ,
      ‖innerDensity Y q t s θ x ν I (scaleB n p I.card j₀ q) c₀ H -
        innerDensity Y q t s θ x ν I 0 c₀ H‖ ≤
      C^I.card * goalRate n p * exp (-(∑ j, θ j*x j)/2) := by
  obtain ⟨A,g,_,gp,τ,tt,b⟩ := uniform_lower mn kp kn ln bn hn
  have cp := prePrice_pos L H T
  refine ⟨prePrice L H T * exp A * √(Real.pi/g) / (2*Real.pi),by positivity,τ,tt,?_⟩
  intro n p hn' hp rate P Y std law des ν hv I ne io θ s ht tp ss q t mass loc j₀ jp su x th c₀
  exact Smoothing.remove gp cp.le ht th
    (b n p rate P Y std law des ν hv I ne io θ s ht tp ss q t mass)
    (fun _ h => prefactor_diff loc ne jp su tp x h) c₀

end HD44.Six.Counts.SparseRank.Tiles
