import HD44.XGWave
import HD44.XGChart
import HD44.WZScalar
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

open Tiles (QuadraticExp stencil4 stencil33 stencil4_limit stencil33_limit)
private theorem chart_single (cen : Tilt.Central n (rowsOf F) q η T t) {θ : Vec p} (ht : On θ I)
    (v : I → ℝ) (i : Vec p) :
    QuadraticExp (fun r => chartExp n F q t I θ v (r • shiftArr n i))
      (shiftP n F q t I θ v i) (shiftQ n F q t I θ v i i) := by
  simpa using chart_expansion cen ht v i i 1 0

theorem point4 (P : RowLaw p) (cen : Tilt.Central n (rowsOf F) q η T t) (I : Finset (Fin p)) (κ : ℝ)
    (i : Vec p) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :
    Tendsto (stencil4 (fun s => Complex.exp (probeArg n P F q t I κ i i s 0 u y)))
      (𝓝[≠] (0:ℝ)) (𝓝 (probeScalar4 n P F q t I κ i u y)) := by
  let S := selectSigns I u
  let θ := canonicalTilt P I S κ y.1
  have hx := chart_single cen (canonicalTilt_control P I S κ y.1).1 y.2 i
  have h0 : chartExp n F q t I θ y.2 ((0:ℝ) • shiftArr n i) = 0 := by
    rw [zero_smul, chartExp_zero]
  simpa only [probeScalar4, probeArg, Complex.ofReal_zero, zero_mul, add_zero,
    zero_pow (by decide : 2 ≠ 0), zero_smul] using
    stencil4_limit (amp I S θ y.2 i) hx h0

theorem point33 (P : RowLaw p) (cen : Tilt.Central n (rowsOf F) q η T t) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Vec p) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :
    Tendsto (stencil33 (fun s w => Complex.exp (probeArg n P F q t I κ i l s w u y)))
      (𝓝[≠] (0:ℝ)) (𝓝 (probeScalar33 n P F q t I κ i l u y)) := by
  let S := selectSigns I u
  let θ := canonicalTilt P I S κ y.1
  let X := fun a b : ℝ => chartExp n F q t I θ y.2 (a • shiftArr n i + b • shiftArr n l)
  have ht : On θ I := (canonicalTilt_control P I S κ y.1).1
  refine stencil33_limit (F:=X) (Q:=shiftQ n F q t I θ y.2 i i) (W:=shiftQ n F q t I θ y.2 l l)
    (amp I S θ y.2 i) (amp I S θ y.2 l) ?_
  intro a b
  simpa only [X, smul_add, smul_smul] using chart_expansion cen ht y.2 i l a b


end HD44.Six.Counts.SparseRank.Pop
