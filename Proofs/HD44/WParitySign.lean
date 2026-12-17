import HD44.WParityPair
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


open Parity (flip_tilt flip_inner)

theorem canonical_reflect (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ν : ProbabilityMeasure ℝ) (q t σ c₀ H : ℝ) (u : I → Bool) (x : I → ℝ) :
    innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) (reflectLaw ν) I σ c₀ H =
    innerDensity Y q t (selectSigns I (Parity.flip u))
      (canonicalTilt Y I (selectSigns I (Parity.flip u)) κ x)
      (extendI I x) ν I σ c₀ H := by
  rw [←innerDensity_reflect,flip_tilt mn kp law r cl io]
  exact flip_inner u (canonicalTilt_spec mn kp law r cl io (fun i _ => select_abs I u i) x).1

/-- Reflecting the entire row of multipliers leaves the sum over the
signed orthants unchanged. The spatial domain may be any common set. -/
theorem sum_innerDensity_reflect (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (ν : ProbabilityMeasure ℝ) (q t σ c₀ H : ℝ) (E : Set (I → ℝ)) :
    (∑ u : I → Bool, ∫ x in E, (innerDensity Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) (reflectLaw ν) I σ c₀ H).re) =
    ∑ u : I → Bool, ∫ x in E, (innerDensity Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) ν I σ c₀ H).re := by
  simp_rw [canonical_reflect mn kp law r cl io]
  exact Parity.sum_flip (fun u => ∫ x in E, (innerDensity Y q t (selectSigns I u)
    (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) ν I σ c₀ H).re)

end HD44.Six.Counts.SparseRank.Tiles
