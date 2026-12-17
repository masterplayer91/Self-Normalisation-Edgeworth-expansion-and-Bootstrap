import HD44.XGScaleGood
import HD44.XGScalePoint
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

open Tiles (fullMass stencil22)
def wave22Sigma (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) (x v : I → ℝ) : ℂ :=
  gaussianWave P I κ u x v * probeScalar22Sigma n P F q t I κ u (x,v)

theorem cancel22 (kp : 0 < κ) (law : Laws P M κ K b ρ) (fac : Factor P F)
    (cen : Tilt.Central n (rowsOf F) q η T t) (ne : I.Nonempty) :
    fullMass I (fun _ => cut n (rowsOf F) q t) (wave22Sigma n P F q t I κ) = 0 := by
  let c := cut n (rowsOf F) q t
  have lim : Tendsto (fun j => fullMass I (fun _ => c) (quot22 P F I κ c (mesh j))) atTop
      (𝓝 (fullMass I (fun _ => c) (wave22Sigma n P F q t I κ))) := by
    refine quot_limit n kp law ne (quot22 P F I κ c) (wave22Sigma n P F q t I κ)
      (fun u h y => stencil22 (fun s => Complex.exp (scaleArg P F I κ c (rootScale s) u y)) h)
      (probeScalar22Sigma n P F q t I κ) (quot22_cont P F I κ c) ?_
      (fun _ _ _ => rfl) (fun u =>
        Tiles.Envelope.tame22 (fun s y => scaleArg P F I κ c (rootScale s) u y)
          (scale_small P kp F c I u)) (point22 law.std fac cen κ) (fun _ => c)
    intro h u x v
    simp only [quot22,scaleWave,Tiles.st22_mul]
  exact tendsto_nhds_unique lim (tendsto_const_nhds.congr' (transfer22 kp law fac ne n c).symm)

end HD44.Six.Counts.SparseRank.Pop
