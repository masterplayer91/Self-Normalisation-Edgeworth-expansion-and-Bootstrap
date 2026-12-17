import HD44.XGRadial
import HD44.XGScaleSmall
import HD44.XGPoint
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

open Tiles (QuadraticExp stencil22)
theorem root_expansion (V B : ℂ) :
    QuadraticExp (fun h => ((rootScale h:ℂ)^2-1)*V/2-((rootScale h:ℂ)-1)*B)
      (V/2+-B/2) (B/8) := by
  let f : ℝ → ℂ := fun h => -(h:ℂ)*V/16+(h:ℂ)^2*V/128
  have hc : Continuous f := by unfold f;fun_prop
  have ht : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa [f] using hc.continuousWithinAt (s:={(0:ℝ)}ᶜ) (x:=0) |>.tendsto
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
  simp only [f,rootScale]
  push_cast
  field_simp
  ring

theorem point22 (std : standardRows P) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (κ : ℝ) (u : I → Bool)
    (y : (I → ℝ) × (I → ℝ)) :
    Tendsto (stencil22 (fun s => Complex.exp (scaleArg P F I κ (cut n (rowsOf F) q t)
      (rootScale s) u y))) (𝓝[≠] (0:ℝ)) (𝓝 (probeScalar22Sigma n P F q t I κ u y)) := by
  let S := selectSigns I u
  let θ := canonicalTilt P I S κ y.1
  let V := Pop.variance F I S θ y.2
  let B := boundary I θ y.2 (cut n (rowsOf F) q t)
  have ht : On θ I := (canonicalTilt_control P I S κ y.1).1
  have a := Tiles.stencil22_limit 0 (root_expansion V B) (by simp [rootScale])
  simp only [probeScalar22Sigma]
  rw [radial_P std fac cen ht,radial_Q std fac cen ht]
  simpa only [Tiles.c22,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,zero_add] using a

end HD44.Six.Counts.SparseRank.Pop
