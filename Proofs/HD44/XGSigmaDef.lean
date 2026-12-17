import HD44.XGWave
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

def probeScalar22Sigma (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ y.1
  let V := ∑ l, amp I s θ y.2 (rowsOf F l) ^ 2
  let B := ∑ l, shiftP n F q t I θ y.2 (rowsOf F l)
  let C := ∑ l, ∑ m, shiftQ n F q t I θ y.2 (rowsOf F l) (rowsOf F m)
  (V/2+B)^2/2+C

def probeScalar (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) : ℂ :=
  (n:ℂ) * (∫ w, probeScalar4 n P F q t I κ (popDirection n w) u y ∂(P:Measure (Vec p))) +
    (n:ℂ)^2/2 * (∫ w : Vec p × Vec p, probeScalar33 n P F q t I κ
      (popDirection n w.1) (popDirection n w.2) u y ∂(P:Measure (Vec p)).prod (P:Measure (Vec p))) -
      1/(n:ℂ) * probeScalar22Sigma n P F q t I κ u y

def popWave (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x v : I → ℝ) : ℂ :=
  gaussianWave P I κ u x v * probeScalar n P F q t I κ u (x,v)

end HD44.Six.Counts.SparseRank.Pop
