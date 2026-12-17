import HD44.WZDiagDensityCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir)
open Winner (freq)
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ q t h : ℝ}

namespace Diag

theorem mgf_integrable {θ : Vec p} (ht : On θ I) (Y : Rows n p)
    (q t : ℝ) (i : Fin n) (h : ℝ) (u : I → Bool) :
    Integrable (fun y => ‖Complex.exp (Uniform.Cubic.pair
      (∑ j : I,θ j * offset Y q t I i h u y j)
      (∑ j : I,(0:I → ℝ) j * offset Y q t I i h u y j))‖) (gaussianReal 0 1) := by
  have e := ((scalar_mgf (((√h:ℝ):ℂ) * amp Y I (selectSigns I u) θ 0 i)).1.const_mul
      (Complex.exp (chartExp Y q t I θ 0 (h • shiftArr Y i)))).norm
  refine e.congr (ae_of_all _ fun y => ?_)
  dsimp only
  rw [phase Y q t ht i h u 0 y,Complex.exp_add]

end Diag
end HD44.Six.Counts.SparseRank.Tiles
