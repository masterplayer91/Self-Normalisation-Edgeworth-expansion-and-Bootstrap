import HD44.WZDiagMgf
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

theorem offset_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (i : Fin n) (h : ℝ) (u : I → Bool) : Continuous (offset Y q t I i h u) := by
  unfold offset
  fun_prop

theorem integral_norm (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (i : Fin n) (h : ℝ) (u : I → Bool) (x v : I → ℝ) (y : ℝ) :
    ‖integrand Y q t I κ i h u x v y‖ =
      gaussEnvelope Y I κ u x * exp (-(∑ l,(∑ j : I,
        (selectSigns I u j * trim Y l j / √(n:ℝ)) * v j)^2)/2) *
      ‖Complex.exp (Uniform.Cubic.pair
        (∑ j : I,canonicalTilt Y I (selectSigns I u) κ x j * offset Y q t I i h u y j)
        (∑ j : I,(0:I → ℝ) j * offset Y q t I i h u y j))‖ := by
  simp only [integrand,gaussianWave,gaussEnvelope,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (exp_pos _),Complex.norm_exp,Uniform.Cubic.pair,Complex.add_re,Complex.ofReal_re,
    Complex.mul_re,Complex.I_re,Complex.I_im,Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero]

end Diag
end HD44.Six.Counts.SparseRank.Tiles
