import HD44.GradeParity
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
def fittedX (a : ℂ) (w : ℝ) := a * (w:ℂ)
def fittedY (v : ℂ) (w : ℝ) := v * ((w:ℂ)^2-1)

/-- Even part of the multiplier expansion through total weighted order four.
Here r is the fourth raw moment and v marks centered covariance noise. -/
def fittedCumulant (r : ℂ) (a v : Fin n → ℂ) :=
  Complex.exp (∑ i,a i^2/2) * (1 +
    (∑ i, ((r-3)*a i^4/24 + (r-1)*(a i^2*v i/2+v i^2/2))) +
    (∑ i,(a i^3/6+a i*v i))^2/2)

end HD44.Six.Counts.SparseRank.Tiles
