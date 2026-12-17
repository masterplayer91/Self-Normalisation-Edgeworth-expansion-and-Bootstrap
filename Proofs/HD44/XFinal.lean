import HD44.XUniform
import HD44.XTailFinal

/-! The observed comparison and the growing-dimension two-run theorem. -/

namespace HD44
open OrdinaryWildThreeHalves.Calibration.Endpoints
variable {η M κ K b ρ : ℝ}

namespace Six.Counts.SparseRank.Pop

/-- The same-sample comparison for both observed displacements.
The upper bound on η is only needed in the subsequent coverage argument. -/
theorem observed_low_bounds (ep : 0 < η) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    ObservedLowBounds η M κ K b ρ :=
  observed_of_paired mn ep kp ku bp ru (uniform_paired mn kp K b ρ)

end Six.Counts.SparseRank.Pop

/-- Theorem 4.4, growing dimension, with the exact two-run rank decision.
The constant is chosen before n, p, and the standardized row law. -/
theorem theorem_4_4_growing (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    Target η M κ K b ρ :=
  Six.Counts.SparseRank.Tiles.target_of_observed_low ep eu mn kp ku bp ru
    (Six.Counts.SparseRank.Pop.observed_low_bounds ep mn kp ku bp ru)

/-- The same result with the target, rate, and error expanded. -/
theorem two_run_coverage (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p], ∀ P : RowLaw p,
      Laws P M κ K b ρ →
        sSup ((fun a => |coverage P (@twoRun n p _ Wild45.W₁ Wild45.W₂) a - a|) ''
          Set.Icc η (1-η)) ≤ C * ((1+Real.log n+Real.log p)^6 / (n:ℝ)^2) :=
  theorem_4_4_growing ep eu mn kp ku bp ru

end HD44
