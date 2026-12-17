import HD44.UpperBand
import HD44.StatisticalCore
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

def stripFee (T M b ρ B : ℝ) :=
  8*(T*priceTilt M T*(2*dens0+(mixedCost T b ρ B+1)))

theorem moving_strip (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < min (room M H T b ρ) (room M 1 T b ρ))
    (bn : 0 ≤ B) (mf : ∀ j,Measurable (F j)) (ctl : Control P loc F b ρ B H)
    (lp : stripFee T M b ρ B ≤ L) : StripBound P q T M L F := by
  have z := speed_pos T bp ru
  have dp := dens0_pos
  have tp := zero_le_one.trans loc.Ap
  refine ⟨mixedCost T b ρ B,?_,lp,?_⟩
  · unfold mixedCost globalCost; positivity
  intro j i k ne y s hs
  have ss : |s| = 1 := by rcases hs with rfl|rfl <;> norm_num
  exact moving_band mn hn bp ru law loc small bn mf ctl ss j i k ne y

theorem two_fixed_of_control (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < min (room M H T b ρ) (room M 1 T b ρ))
    (bn : 0 ≤ B) (mf : ∀ j,Measurable (F j)) (ctl : Control P loc F b ρ B H)
    (j : Fin p) : TwoFixed P (guard q T F j) 1 (stripFee T M b ρ B) := by
  have z := speed_pos T bp ru
  have dp := dens0_pos
  have tp := zero_le_one.trans loc.Ap
  exact two_fixed_of_band loc law.std law.mom mn mf
    (moving_strip mn hn bp ru law loc small bn mf ctl le_rfl)
    (by unfold stripFee priceTilt mixedCost globalCost; positivity) j

end Osc
end HD44.Six
