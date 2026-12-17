import HD44.WZInversion
import HD44.WZSlack
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

def Through (P : RowLaw p) (I : Finset (Fin p)) (s θ x : Vec p) :=
  ∀ i ∈ I,(∑ j,(s i * correl P i j * s j) * θ j) = x i

def quadratic (P : RowLaw p) (θ : Vec p) :=
  ∑ i,∑ j, θ i * correl P i j * θ j

def canonicalTilt (P : RowLaw p) (I : Finset (Fin p)) (s : Vec p) (κ : ℝ) :
    (I → ℝ) →L[ℝ] Vec p :=
  if h : ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      Through P I s (L x) (extendI I x) ∧
      ∑ j, (L x j)^2 ≤ (2/κ)^2 * ∑ j : I, x j^2 then h.choose else 0

theorem canonicalTilt_spec (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (I : Finset (Fin p)) (hs : ∀ i ∈ I, |s i| = 1) (x : I → ℝ) :
    On (canonicalTilt P I s κ x) I ∧
    Through P I s (canonicalTilt P I s κ x) (extendI I x) ∧
    ∑ j,(canonicalTilt P I s κ x j)^2 ≤ (2/κ)^2 * ∑ j : I,x j^2 := by
  have h : ∃ L : (I → ℝ) →L[ℝ] Vec p, ∀ x : I → ℝ, On (L x) I ∧
      Through P I s (L x) (extendI I x) ∧
      ∑ j,(L x j)^2 ≤ (2/κ)^2 * ∑ j : I,x j^2 := Tiles.solve_pop_map kp law I hs
  rw [canonicalTilt,dif_pos h]
  exact h.choose_spec x

def gaussEnvelope (P : RowLaw p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x : I → ℝ) :=
  exp (-(∑ i, canonicalTilt P I (selectSigns I u) κ x i * extendI I x i)/2)

def gaussianWave (P : RowLaw p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool)
    (x v : I → ℝ) : ℂ :=
  (gaussEnvelope P I κ u x : ℂ) *
    (exp (-quadratic P (signDir (selectSigns I u) (extendI I v))/2) : ℂ)

theorem energy_at (hon : On θ I) (through : Through P I s θ z) :
    quadratic P (signDir s θ) = ∑ i, θ i * z i := by
  unfold quadratic
  apply sum_congr rfl
  intro i _
  by_cases hi : i ∈ I
  · rw [←through i hi,mul_sum]
    exact sum_congr rfl fun j _ => by simp only [signDir]; ring
  simp [signDir,hon i hi]

theorem nonneg_at (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (hon : On θ I) (through : Through P I s θ z) :
    0 ≤ ∑ i, θ i * z i := by
  rw [←energy_at hon through]
  exact le_trans (by positivity) (law.spec _).1

theorem weight_exact (hon : On θ I) (through : Through P I s θ z) (σ : ℝ) :
    Tiles.localWeight θ z σ * exp (quadratic P (signDir s θ)/2) =
    exp (σ^2/2 * ∑ i, θ i^2) * exp (-(∑ i,θ i*z i)/2) := by
  rw [Tiles.localWeight,energy_at hon through,←exp_add,←exp_add]
  ring_nf

end HD44.Six.Counts.SparseRank.Pop
