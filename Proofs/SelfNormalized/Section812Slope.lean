/-
  §8.12, slope bounds for the fitted expansion `G` (input `slopeR`/`slopeL` of
  `InnerLevelData.ofExpansion` and `OuterLevelData.ofExpansion`).
  From Theorem 4.1's secant inequality `gaussian_secant_lower` for the Gaussian maximum CDF `F`:
  * `gauss_slope_right`: `F(t+δ) - F(t) ≥ δ m / ((t+δ-q) e^{(t+δ-q) max(0,t+δ)})` when `F(t)-F(q) ≥ m`;
  * `gauss_slope_left`: `F(t) - F(t-δ) ≥ δ m / ((t-q) e^{(t-q) max(0,t)})` when `F(t-δ)-F(q) ≥ m`;
  * `slope_of_perturbation`: if `G = F + C` with `C` `L`-Lipschitz near `t` and `F` has slope `f₁`
    on both sides, then `G` has the two slope bounds with `f₀ = f₁ - L`.
-/
import SelfNormalized.Section811SignedSieve

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section812Slope
open WildCountSupport.PopulationAssembly WildWinnerShift

theorem gauss_slope_right {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (diag : ∀ j, (∑ i, A j i * A j i) = 1) {q t δ m : ℝ} (hq : q ≤ t) (hδ : 0 < δ)
    (hm : m ≤ gaussianMaxCDF A t - gaussianMaxCDF A q) :
    δ * m / ((t + δ - q) * Real.exp ((t + δ - q) * max 0 (t + δ))) ≤
      gaussianMaxCDF A (t + δ) - gaussianMaxCDF A t := by
  have sec := gaussian_secant_lower A diag hq (by linarith : t ≤ t + δ)
  have hpos : 0 < (t + δ - q) * Real.exp ((t + δ - q) * max 0 (t + δ)) := by
    have : 0 < t + δ - q := by linarith
    positivity
  rw [div_le_iff₀ hpos]
  have e : t + δ - t = δ := by ring
  rw [e] at sec
  nlinarith [mul_le_mul_of_nonneg_left hm hδ.le]

theorem gauss_slope_left {p : ℕ} [NeZero p] (A : Matrix (Fin p) (Fin p) ℝ)
    (diag : ∀ j, (∑ i, A j i * A j i) = 1) {q t δ m : ℝ} (hq : q ≤ t - δ) (hδ : 0 < δ)
    (hm : m ≤ gaussianMaxCDF A (t - δ) - gaussianMaxCDF A q) :
    δ * m / ((t - q) * Real.exp ((t - q) * max 0 t)) ≤
      gaussianMaxCDF A t - gaussianMaxCDF A (t - δ) := by
  have sec := gaussian_secant_lower A diag hq (by linarith : t - δ ≤ t)
  have hpos : 0 < (t - q) * Real.exp ((t - q) * max 0 t) := by
    have : 0 < t - q := by linarith
    positivity
  rw [div_le_iff₀ hpos]
  have e : t - (t - δ) = δ := by ring
  rw [e] at sec
  nlinarith [mul_le_mul_of_nonneg_left hm hδ.le]

/-- Slopes survive a Lipschitz perturbation. -/
theorem slope_of_perturbation (F C : ℝ → ℝ) {t δ f₁ L : ℝ} (hδ : 0 ≤ δ)
    (hR : F t + f₁ * δ ≤ F (t + δ)) (hL : F (t - δ) ≤ F t - f₁ * δ)
    (hCR : |C (t + δ) - C t| ≤ L * δ) (hCL : |C t - C (t - δ)| ≤ L * δ) :
    (F t + C t) + (f₁ - L) * δ ≤ F (t + δ) + C (t + δ) ∧
      F (t - δ) + C (t - δ) ≤ (F t + C t) - (f₁ - L) * δ := by
  have a := (abs_le.mp hCR).1
  have b := (abs_le.mp hCL).1
  constructor <;> nlinarith

end Section812Slope
end OrdinaryWildThreeHalves
