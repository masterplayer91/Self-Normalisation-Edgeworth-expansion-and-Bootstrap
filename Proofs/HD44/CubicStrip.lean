import HD44.CubicInfluence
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

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i k : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {r : Fin d.count} {Q : Fin n → RowLaw p}

variable {d} (sc : d.Scale n P j B)
  (loc : Location n p q T) (ss : |s|=1) (std : standardRows P) (mom : Sixth (P:Measure (Vec p)) M)

def FacesOfScale (P : RowLaw p) (B : ℝ) (F : Faces n p) :=
  ∀ j, ∃ d : Cubic p, d.Scale n P j B ∧ F j = d.face

def range (M B T b ρ : ℝ) :=
  min (sizeCut B T b ρ) (min (room M (strength B T) T b ρ) (room M 1 T b ρ))

theorem range_pos (mn : 0 ≤ M) (tp : 1 ≤ T) (bp : 0 < b) (ru : ρ < 1) (B : ℝ) :
    0 < range M B T b ρ :=
  lt_min (by unfold sizeCut;positivity) (lt_min (room_pos mn (strength_pos B T).le tp bp ru)
    (room_pos mn zero_le_one tp bp ru))

theorem faces_meas (h : FacesOfScale P B F) (j : Fin p) : Measurable (F j) := by
  obtain ⟨d,_,e⟩ := h j;rw [e]; exact d.face_m

theorem control (bp : 0 < b) (ru : ρ < 1) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (h : FacesOfScale P B F)
    (small : goalRate n p < sizeCut B T b ρ) :
    Control P loc F b ρ (price B T) (strength B T) := by
  constructor
  · intro j i k _ z s ss
    obtain ⟨d,sc,e⟩ := h j
    rw [e]
    exact cubic_low sc loc ss law.std law.mom i k z
  intro j i k _ z s ss t lo hi
  obtain ⟨d,sc,e⟩ := h j
  exact cubic_block sc loc ss law.std law.mom bp ru small lo hi i k z e
    (fee_two (zero_le_one.trans sc.one) T)

theorem cubic_strip (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (h : FacesOfScale P B F)
    (small : goalRate n p < range M B T b ρ) (j : Fin p) :
    TwoFixed P (guard q T F j) 1 (stripFee T M b ρ (price B T)) := by
  obtain ⟨u,v⟩ := lt_min_iff.mp small
  obtain ⟨_,sc,_⟩ := h j
  have k := fee_two (zero_le_one.trans sc.one) T
  exact two_fixed_of_control mn (strength_pos B T).le bp ru law loc v
    (by linarith : 0 ≤ price B T) (faces_meas h) (control bp ru law loc h u) j

theorem cubic_thin (mn : 0 ≤ M) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (h : FacesOfScale P B F)
    (small : goalRate n p < min 1 (range M B T b ρ)) (j : Fin p) :
    Thin P (guard q T F j) 1 (stripFee T M b ρ (price B T)) := by
  obtain ⟨r,u⟩ := lt_min_iff.mp small
  exact no_freezing (guard_meas (faces_meas h)) (cubic_strip mn bp ru law loc h u j) r

end Cubic
end Osc
end HD44.Six
