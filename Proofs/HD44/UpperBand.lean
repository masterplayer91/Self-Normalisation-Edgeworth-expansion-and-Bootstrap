import HD44.LowEstimate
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

open Perturb
open Wild45 (setAt)
variable {i l : Fin n} {y : Vec p × Vec p}

/-- Conditions in sample space, for one frequency. Neither an integral of
an oscillation nor a strip probability is assumed. -/
structure Block (Q : Fin n → RowLaw p) (f : Rows n p → ℝ) (H B b ρ T t : ℝ) where
  S : Finset (Fin n)
  G : Fin n → Set (Vec p)
  mg : ∀ l,MeasurableSet (G l)
  rare : ∀ l ∈ S, (Q l : Measure (Vec p)).real (G l)ᶜ ≤ min (1/2) (lossRate b ρ T/4)
  out : ∀ l,l ∉ S → G l = ∅
  E : Set (Rows n p)
  me : MeasurableSet E
  price : (indRows Q).real E ≤ B/(n:ℝ)^2
  U : ℝ
  split : ∀ x ∉ E, Nonempty (Split G x f H U)
  count : intCost*(|t| * U) + 2*Dsize n p ≤ speedAt n b ρ T t/4 * S.card

theorem exp_saving (n p : ℕ) [NeZero n] [NeZero p] :
    exp (-(2*Dsize n p)) ≤ 1/(n:ℝ)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have u : log (n:ℝ) ≤ Dsize n p := by unfold Dsize;linarith [log_natCast_nonneg p]
  rw [exp_neg,←one_div]
  apply one_div_le_one_div_of_le (by positivity)
  simpa [two_mul,exp_add,exp_log np,sq] using
    (exp_le_exp.mpr (show 2*log (n:ℝ) ≤ 2*Dsize n p by linarith))

theorem upper_band (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < room M H T b ρ)
    (ss : |s|=1) (j : Fin p) (i k : Fin n) (y : Vec p × Vec p) (mf : ∀ j,Measurable (F j))
    (lo : 1 ≤ |t|) (hi : |t| ≤ lastFrequency (goalRate n p/q))
    (a : Block (tiltedRows P loc ss j i k y)
      (offset 1 s F j (frozen i k y)) H B b ρ T t) :
    ‖χ P q T s F j i k y t‖ ≤ (B+1)/(n:ℝ)^2 := by
  have g := swap_decay mn hn bp ru law loc small lo hi ss i k y j
    a.mg a.rare a.out (offset_m (frozen_meas i k y) mf) a.me a.split
  rw [χ,actual_product loc ss,FT,add_div]
  simp only [Complex.ofReal_one,one_mul]
  refine g.trans (add_le_add a.price ?_)
  exact (exp_le_exp.mpr (by linarith only [a.count])).trans (exp_saving n p)

structure Control (P : RowLaw p) (loc : Location n p q T)
    (F : Faces n p) (b ρ B H : ℝ) : Prop where
  low : ∀ j i k, i ≠ k → ∀ y {s : ℝ} (ss : |s|=1),
    Influence (indRows (tiltedRows P loc ss j i k y)) j T B (fun x => F j (frozen i k y x))
  high : ∀ j i k, i ≠ k → ∀ y {s : ℝ} (ss : |s|=1), ∀ t,
    Dsize n p < |t| → |t| ≤ lastFrequency (goalRate n p/q) →
    Nonempty (Block (tiltedRows P loc ss j i k y)
      (offset 1 s F j (frozen i k y)) H B b ρ T t)

def mixedCost (T b ρ B : ℝ) :=
  globalCost T (speed b ρ T) (exp 2) (B+1) (8*B/speed b ρ T)

theorem moving_band (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (small : goalRate n p < min (room M H T b ρ) (room M 1 T b ρ))
    (bn : 0 ≤ B) (mf : ∀ j,Measurable (F j)) (ctl : Control P loc F b ρ B H)
    (ss : |s|=1) (j : Fin p) (i k : Fin n) (ne : i ≠ k) (y : Vec p × Vec p) :
    bandCost P q T s F j (frozen i k y) ≤ mixedCost T b ρ B := by
  have cp := speed_pos T bp ru
  obtain ⟨hs,ls⟩ := lt_min_iff.mp small
  have wp : 0 ≤ 8*B/speed b ρ T := by positivity
  apply band_bound loc mf i k y cp (exp_pos _).le (by positivity : 0 ≤ B+1) wp
  intro t lo hi
  rcases le_or_gt |t| (Dsize n p) with h|h
  · have r := lower_band mn bp ru law loc ls ss j i k y bn (mf j) (ctl.low j i k ne y ss) lo hi h
    have a : t ∈ Set.Icc (-Dsize n p) (Dsize n p) := abs_le.mp h
    rw [localFee,Set.indicator_of_mem a]
    exact r.trans (add_le_add (le_add_of_nonneg_right (by positivity)) le_rfl)
  obtain ⟨d⟩ := ctl.high j i k ne y ss t h hi
  apply (upper_band mn hn bp ru law loc hs ss j i k y mf lo hi d).trans
  exact (le_add_of_nonneg_left (by positivity : 0 ≤ exp 2*exp (-speed b ρ T*t^2))).trans
    (le_add_of_nonneg_right (mul_nonneg wp (fee_nn _)))
end Osc
end HD44.Six
