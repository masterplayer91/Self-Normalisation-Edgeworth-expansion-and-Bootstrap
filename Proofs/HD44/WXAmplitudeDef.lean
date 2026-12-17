import HD44.WBaseDef
import HD44.WCoreNoise
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (On extendI selectSigns signDir prefactor frequency)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {κ : ℝ} {s θ : Vec p} {u : I → Bool} {x : I → ℝ}

def amp (Y : Rows n p) (I : Finset (Fin p)) (s θ : Vec p) (v : I → ℝ) (l : Fin n) :=
  Uniform.Cubic.pair (Uniform.Cubic.frequency Y (signDir s θ) 1 l)
    (Uniform.Cubic.frequency Y (signDir s (extendI I v)) 1 l)

theorem amp_linear (Y : Rows n p) (I : Finset (Fin p)) (s θ : Vec p) (v : I → ℝ)
    (w : Vec n) :
    (∑ l, amp Y I s θ v l * (w l:ℂ)) = Uniform.Cubic.pair
      (∑ m,signDir s θ m*fitLinear Y m w) (∑ m,signDir s (extendI I v) m*fitLinear Y m w) := by
  have h (d : Vec p) : (∑ i,Uniform.Cubic.frequency Y d 1 i*w i) = ∑ j,d j*fitLinear Y j w := by
    simpa only [one_mul] using MarkLF.linear_dot Y d 1 w
  rw [←h,←h]
  simp only [amp,Uniform.Cubic.pair,add_mul,sum_add_distrib,Complex.ofReal_sum,
    Complex.ofReal_mul,sum_mul]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

end HD44.Six.Counts.SparseRank.Tiles
