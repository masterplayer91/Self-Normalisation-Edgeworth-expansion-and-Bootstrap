import HD44.AffineEntries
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

def facePrice (M T b ρ : ℝ) := 8*(T*priceTilt M T*(2*dens0+(affineCost b ρ T+1)))

theorem affineCost_nn (b ρ : ℝ) (tp : 1 ≤ T) : 0 ≤ affineCost b ρ T := by
  have a := dens0_pos
  have g := zero_le_one.trans tp
  unfold affineCost globalCost;dsimp;positivity

theorem additive_strip (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ)
    (mf : ∀ j,Measurable (F j)) (add : Additive F H)
    (lp : facePrice M T b ρ ≤ L) :
    StripBound P q T M L F := by
  refine ⟨affineCost b ρ T,affineCost_nn b ρ loc.Ap,lp,?_⟩
  intro j i k _ y s hs
  have ss : |s|=1 := by rcases hs with rfl|rfl <;> norm_num
  exact affine_band mn hn bp ru law loc small mf add ss j i k y

/-- Uniform bound for actual hyperplane faces in the lifted moments. The
row law need not have independent coordinates. The replacement values,
coordinates and affine intercepts are unrestricted. -/
theorem affine_strip (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M (1+H) T b ρ)
    (a : Fin p → ℝ) (d : Fin p → Index p → ℝ)
    (nz : ∀ j, d j (single j) = 0) (hm : ∀ j, mass n (d j) ≤ H) :
    ∀ j, TwoFixed P (guard q T (affineFace n a d) j) 1 (facePrice M T b ρ) := by
  have v := additive_strip mn (by positivity : 0 ≤ 1+H) bp ru law loc small
    (affine_meas n a d) (is_additive a d nz hm) le_rfl
  have tp := zero_le_one.trans loc.Ap
  have dp := dens0_pos
  have ep := affineCost_nn b ρ loc.Ap
  exact two_fixed_of_band loc law.std law.mom mn (affine_meas n a d) v
    (by unfold facePrice priceTilt; positivity)

theorem affine_thin (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < min 1 (room M (1+H) T b ρ))
    (a : Fin p → ℝ) (d : Fin p → Index p → ℝ)
    (nz : ∀ j, d j (single j) = 0) (hm : ∀ j, mass n (d j) ≤ H) (j : Fin p) :
    Thin P (guard q T (affineFace n a d) j) 1 (facePrice M T b ρ) := by
  obtain ⟨r,u⟩ := lt_min_iff.mp small
  exact no_freezing (guard_meas (affine_meas n a d))
    (affine_strip mn hn bp ru law loc u a d nz hm j) r

end Osc
end HD44.Six
