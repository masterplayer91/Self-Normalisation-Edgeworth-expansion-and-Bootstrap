import HD44.SComplete
import HD44.UTensors
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {η M κ K b ρ : ℝ}

/-- The coefficients and number of terms in each observed polynomial are
controlled uniformly before the sample is drawn. Both the derivative bound
and the deterministic weights are supplied by the Gaussian chart. -/
theorem observed_empirical (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) :
    let T := locationCost η K
    ∃ A : ℝ, 1+4*M ≤ A ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F → Osc.Cubic.Empirical P A (polynomials P n q a) := by
  obtain ⟨A,ap,τ,tp,cert⟩ := observed_tensors (b:=b) (ρ:=ρ) ep mn kp ku
  refine ⟨A,ap,τ,tp,?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac j
  exact ⟨face P n (movingFace P n q a j),cert n p rate rs P law a ac q loc lo pos F fac j,rfl⟩

end HD44.Six.Counts.SparseRank
