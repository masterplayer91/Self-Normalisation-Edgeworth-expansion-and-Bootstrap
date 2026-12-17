import HD44.WZDiagDef
import HD44.WZDiagScalar
import HD44.WZInversion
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
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ q t h : ℝ}

namespace Diag
variable {θ : Vec p}

theorem amp_row (Y : Rows n p) (s : Vec p) (ht : On θ I)
    (v : I → ℝ) (i : Fin n) :
    amp Y I s θ v i =
      ∑ j : I, Uniform.Cubic.pair (θ j) (v j) * ((s j * trim Y i j / √(n:ℝ) : ℝ):ℂ) := by
  have fr : Uniform.Cubic.frequency Y (signDir s θ) 1 i =
      ∑ j : I,(s j * trim Y i j / √(n:ℝ)) * θ j := by
    rw [Uniform.Cubic.frequency,Uniform.Cubic.project,
      Gauss.restrict I _ (fun j hj => by simp [signDir,ht j hj]),mul_sum]
    exact sum_congr rfl fun j _ => by unfold signDir; ring
  rw [amp,fr,amp_freq]
  simp only [Uniform.Cubic.pair,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,←sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

theorem phase (Y : Rows n p) (q t : ℝ) (ht : On θ I) (i : Fin n) (h : ℝ)
    (u : I → Bool) (v : I → ℝ) (y : ℝ) :
    Uniform.Cubic.pair (∑ j : I,θ j * offset Y q t I i h u y j)
      (∑ j : I,v j * offset Y q t I i h u y j) =
      chartExp Y q t I θ v (h • shiftArr Y i) +
        ((√h:ℝ):ℂ) * amp Y I (selectSigns I u) θ v i * (y:ℂ) := by
  rw [amp_row Y _ ht,chartExp]
  simp only [Uniform.Cubic.pair,Complex.ofReal_sum,mul_sum,sum_mul,←sum_neg_distrib,
    ←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  unfold offset
  push_cast
  ring

theorem integrate_row (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i : Fin n) (hn : 0 ≤ h) (u : I → Bool) (x v : I → ℝ)
    (ht : On (canonicalTilt Y I (selectSigns I u) κ x) I) :
    (∫ y,integrand Y q t I κ i h u x v y ∂gaussianReal 0 1) =
      diagWave Y q t I κ i h u x v := by
  unfold integrand diagWave
  dsimp only
  simp_rw [phase Y q t ht,Complex.exp_add,mul_assoc ((√h:ℝ):ℂ)]
  rw [integral_const_mul,integral_const_mul]
  let a := amp Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) v i
  have e := (scalar_mgf (((√h:ℝ):ℂ)*a)).2
  rw [mul_pow,←Complex.ofReal_pow,Real.sq_sqrt hn] at e
  simp only [mul_assoc] at e
  rw [e,mul_comm (Complex.exp _)]

end Diag
end HD44.Six.Counts.SparseRank.Tiles
