import HD44.MeanChannels
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

open Correction
def meanTerm (Y : Rows n p) (G : Mat p) (I : Finset (Fin p))
    (u : ℝ) (terms : (Fin m → I) → Term p) :=
  (∑ σ : I → Bool, ∑ js : Fin m → I,
    mixed (normalMass G I σ (marginAt (trim Y) u)) ((labelsOf I js).map basis) 0 *
      value Y (terms js)) / (√(Dsize n p))^m

theorem meanTerm_abs (Y : Rows n p) (G : Mat p) (I : Finset (Fin p))
    (u : ℝ) (terms : (Fin m → I) → Term p) :
    |meanTerm Y G I u terms| ≤ meanMass Y G I u terms := by
  rw [meanTerm,abs_div,abs_of_nonneg (by positivity : 0 ≤ (√(Dsize n p))^m)]
  exact div_le_div_of_nonneg_right ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun σ _ => abs_sum_le_sum_abs ..)) (by positivity)

/-- The pure mean terms in r B₄ - B₂²/2 and B₃²/2. -/
def meanPart (Y : Rows n p) (G : Mat p) (I : Finset (Fin p)) (u r : ℝ) :=
  ((r-3)/24)*meanTerm Y G I u fourLabels + (1/72)*meanTerm Y G I u sixLabels

def meanFactor (M T κ : ℝ) :=
  1 + amplitude M * (blockPrice 4 T κ + blockPrice 6 T κ)

theorem mean_room (mn : 0 ≤ M) (kp : 0 < κ) : 1 ≤ meanFactor M T κ :=
  le_add_of_nonneg_right (mul_nonneg (by unfold amplitude;linarith)
    (add_nonneg (block_price_nn kp) (block_price_nn kp)))

theorem mean_part_bound (mn : 0 ≤ M) (kp : 0 < κ) (ne : I.Nonempty)
    (four : meanMass Y G I u fourLabels ≤ massBound 4 Y F q M T κ I)
    (six : meanMass Y G I u sixLabels ≤ massBound 6 Y F q M T κ I)
    (hr : |r| ≤ 5) :
    |meanPart Y G I u r| ≤ blockScale Y I *
      cover (table F q) (meanFactor M T κ * base M T κ) I := by
  have one : |(r-3)/24| ≤ 1 := by
    rw [abs_le];obtain ⟨l,h⟩ := abs_le.mp hr;constructor <;> linarith
  have two : |(1:ℝ)/72| ≤ 1 := by rw [abs_of_pos (by positivity)];norm_num
  unfold meanPart
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) one).trans ((meanTerm_abs ..).trans four))
    ((mul_le_of_le_one_left (abs_nonneg _) two).trans ((meanTerm_abs ..).trans six))).trans ?_
  have sn : 0 ≤ blockScale Y I :=
    le_min zero_le_one (sum_nonneg fun _ _ => sqrt_nonneg _)
  have h : amplitude M * (blockPrice 4 T κ + blockPrice 6 T κ) ≤
      meanFactor M T κ ^ I.card :=
    le_trans (le_add_of_nonneg_left zero_le_one)
      (le_self_pow₀ (mean_room mn kp) ne.card_pos.ne')
  have b := mul_le_mul_of_nonneg_right h
    (mul_nonneg sn (cover_nn (table_nn F q) (base_nn (M:=M) (T:=T) (κ:=κ)) I))
  unfold massBound cover
  rw [mul_pow]
  unfold cover at b
  linarith only [b]

theorem fitted_mean_bound (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a) (ne : I.Nonempty)
    (hi : I.card ≤ order n p) :
    ∃ G : Mat p,
      (∀ i ∈ I, ∀ j ∈ I, (G * G.transpose) i j = gram (trim Y) i j / n) ∧
      ∀ r, |r| ≤ 5 →
        |meanPart Y G I (cut n (trim Y) q a) r| ≤ blockScale Y I *
          cover (table F q) (meanFactor M T κ * base M T κ) I := by
  obtain ⟨G,eq,four,six⟩ := mean_channels mn ep kp ku law fac loc lo rs design pa ne hi
  exact ⟨G,eq,fun _ hr => mean_part_bound mn kp ne four six hr⟩

end SparseRank
end Counts
end HD44.Six
