import HD44.FrozenFrequency
import HD44.OuterBand
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}
variable {ω : Weights p C} {j : Fin p} {q : ℝ}

open Window
variable {Y : Rows n p → Rows n p} {F : Faces n p}

open GaussianPair
/-- The only frequencies still needed for a two-row face strip. The
phase is the signed, unscaled numerator minus the proposed face.
The measure is the probability tilt by the numerator alone. -/
def bandCost (P : RowLaw p) (q T s : ℝ) (F : Faces n p) (j : Fin p)
    (Y : Rows n p → Rows n p) :=
  ∫ z in Window.band (goalRate n p/q), Window.kernel
    ((sample P n).tilted (exponent q T s j Y)) (offset 1 s F j Y) (goalRate n p/q) z

def StripBound (P : RowLaw p) (q T M L : ℝ) (F : Faces n p) :=
  ∃ A : ℝ, 0 ≤ A ∧ 8*(T*priceTilt M T*(2*dens0+(A+1))) ≤ L ∧
    ∀ (j : Fin p) (i k : Fin n), i ≠ k → ∀ y s, s = 1 ∨ s = -1 →
      bandCost P q T s F j (frozen i k y) ≤ A

theorem frequency_reduction (loc : Location n p q T) (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M) (mf : ∀ j,Measurable (F j))
    (z : StripBound P q T M L F) : FourierStrips P q T L F := by
  obtain ⟨A,an,al,h⟩ := z
  apply stripped loc std mom mn mf (show 0 ≤ A+1 by positivity) al
  intro j i k ik y s hs
  have m := frozen_meas i k y
  have it : Integrable (fun x => exp (exponent q T s j (frozen i k y) x)) (sample P n) :=
    (tilt_bound m q T s j).int _
  haveI : IsProbabilityMeasure ((sample P n).tilted (exponent q T s j (frozen i k y))) :=
    isProbabilityMeasure_tilted it
  exact (except_band _ (offset_m m mf) (div_pos goal_pos loc.sp)).trans
    (add_le_add (h j i k ik y s hs) le_rfl)

theorem two_fixed_of_band (loc : Location n p q T) (std : standardRows P)
    (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M) (mf : ∀ j,Measurable (F j))
    (z : StripBound P q T M L F) (ln : 0 ≤ L) (j : Fin p) :
    TwoFixed P (guard q T F j) 1 L :=
  two_of_transform loc.sp mf (frequency_reduction loc std mom mn mf z) ln le_rfl j

end Correction
end HD44.Six
