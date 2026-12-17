import HD44.WXPolar
import HD44.WXPolarScale
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
variable {a v : Fin n → ℂ} {u : Fin n → ℝ} {r : ℝ}

variable {D E : ℝ} {k : ℕ}

/-- The remainder is linear in the supplied error budget for a small
effective rate. The Gaussian factor depends only on the linear amplitudes. -/
theorem polar_small (hv : ν = W₁ ∨ ν = W₂) (dp : 1 ≤ D) (kp : 1 ≤ k) (ep : 0 < E)
    (up : ∀ i,0 < u i) (ax : ∀ i,4*‖a i‖ ≤ u i) (vy : ∀ i,17*‖v i‖ ≤ u i^2)
    (h3 : (∑ i,u i^3)^4 ≤ D^k*E) (h6 : (∑ i,u i^6) ≤ D^k*E)
    (small : polarThreshold D ^ k * E < 1) :
    ‖generating ν a v - fittedCumulant (Wild45.raw ν 4) a v‖ ≤
      exp (∑ i,a i^2/2).re * polarPrice D ^ k * E := by
  obtain ⟨r,rp,ru,a3,a6,hu,fee⟩ := polar_scale dp kp ep h3 h6 small
  rw [mul_assoc]
  exact (fitted_polarized hv up ax vy rp ru a3 a6 hu).trans
    (mul_le_mul_of_nonneg_left fee (exp_nonneg _))

end HD44.Six.Counts.SparseRank.Tiles
