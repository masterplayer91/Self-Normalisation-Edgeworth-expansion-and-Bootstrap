import HD44.WCoreMass
import HD44.WParity
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

/-- The lower Taylor contribution on the fitted chart reduces to the
cutoff-free even kernel, with no error cost from symmetrizing. -/
theorem sum_core_mass (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (reg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (cp : 0 < c₀)
    (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹) (q t σ R : ℝ) (z : Vec p) :
    (∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I z ∩ innerBall n I R, (innerDensity Y q t
      (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
      (extendI I x) ν I σ c₀ H).re) = evenCoreMass Y q t ν I κ σ R H z := by
  rw [sum_evenInnerDensity mn kp law reg cl io hv,evenCoreMass]
  simp_rw [even_core_density hv ne cp rate]

theorem coreDensity_re_int (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (reg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (cp : 0 < c₀)
    (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹) (q t σ R : ℝ) (z : Vec p) (u : I → Bool) :
    IntegrableOn (fun x => (coreDensity Y q t (selectSigns I u)
      (canonicalTilt Y I (selectSigns I u) κ x) (extendI I x) ν I σ H).re)
      (Uniform.Cubic.orthant I z ∩ innerBall n I R) := by
  simpa only [even_core_density hv ne cp rate] using
    evenInnerDensity_re_int mn kp law reg cl io hv q t σ c₀ H R z u

end HD44.Six.Counts.SparseRank.Tiles
