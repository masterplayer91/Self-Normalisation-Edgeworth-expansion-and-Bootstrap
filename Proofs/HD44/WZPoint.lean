import HD44.WZPointDef
import HD44.WZScalar
import HD44.WZChartExp
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}
open Uniform.Cubic (selectSigns extendI)
open Winner (freq)
variable {P : RowLaw p} {M κ K b ρ q η T t h k : ℝ}


open Uniform.Cubic (On)

private theorem chart_single (cen : Tilt.Central n (trim Y) q η T t) {θ : Vec p} (ht : On θ I)
    (v : I → ℝ) (i : Fin n) :
    QuadraticExp (fun r => chartExp Y q t I θ v (r • shiftArr Y i))
      (shiftP Y q t I θ v i) (shiftQ Y q t I θ v i i) := by
  simpa using chart_expansion cen ht v i i 1 0

theorem point4 (cen : Tilt.Central n (trim Y) q η T t) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :
    Tendsto (stencil4 (fun s => Complex.exp (probeArg Y q t I κ i i s 0 u y)))
      (𝓝[≠] (0:ℝ)) (𝓝 (probeScalar4 Y q t I κ i u y)) := by
  let S := selectSigns I u
  let θ := canonicalTilt Y I S κ y.1
  have hx := chart_single cen (canonicalTilt_control Y I S κ y.1).1 y.2 i
  have h0 : chartExp Y q t I θ y.2 ((0:ℝ) • shiftArr Y i) = 0 := by
    rw [zero_smul, chart_zero]
  simpa only [probeScalar4, probeArg, Complex.ofReal_zero, zero_mul, add_zero,
    zero_pow (by decide : 2 ≠ 0), zero_smul] using
    stencil4_limit (amp Y I S θ y.2 i) hx h0

theorem point22 (cen : Tilt.Central n (trim Y) q η T t) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :
    Tendsto (stencil22 (fun s => Complex.exp (diagArg Y q t I κ i s u y)))
      (𝓝[≠] (0:ℝ)) (𝓝 (probeScalar22 Y q t I κ i u y)) := by
  let S := selectSigns I u
  let θ := canonicalTilt Y I S κ y.1
  have hx := chart_single cen (canonicalTilt_control Y I S κ y.1).1 y.2 i
  have h0 : chartExp Y q t I θ y.2 ((0:ℝ) • shiftArr Y i) = 0 := by
    rw [zero_smul, chart_zero]
  exact stencil22_limit (amp Y I S θ y.2 i) hx h0

theorem point33 (cen : Tilt.Central n (trim Y) q η T t) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) (u : I → Bool) (y : (I → ℝ) × (I → ℝ)) :
    Tendsto (stencil33 (fun s w => Complex.exp (probeArg Y q t I κ i l s w u y)))
      (𝓝[≠] (0:ℝ)) (𝓝 (probeScalar33 Y q t I κ i l u y)) := by
  let S := selectSigns I u
  let θ := canonicalTilt Y I S κ y.1
  let F := fun a b : ℝ => chartExp Y q t I θ y.2 (a • shiftArr Y i + b • shiftArr Y l)
  have ht : On θ I := (canonicalTilt_control Y I S κ y.1).1
  refine stencil33_limit (F:=F) (Q:=shiftQ Y q t I θ y.2 i i) (W:=shiftQ Y q t I θ y.2 l l)
    (amp Y I S θ y.2 i) (amp Y I S θ y.2 l) ?_
  intro a b
  simpa only [F, smul_add, smul_smul] using chart_expansion cen ht y.2 i l a b

end HD44.Six.Counts.SparseRank.Tiles
