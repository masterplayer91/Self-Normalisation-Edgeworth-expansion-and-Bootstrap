/-
  §8.12, the self-normalization lift for the original rows (outer experiment). For `x : Rows n p`
  put `L_j = Σᵢ x_ij / √n` and `δ_j = Σᵢ x_ij²/n - 1`. Then for `t ≥ 0`
  `column x j ≤ t ↔ L_j ≤ t √(1+δ_j)` (`orig_column_le_iff`), and
  `{L ≤ t(1+δ/2) - tδ²/2} ⊆ {column ≤ t} ⊆ {L ≤ t(1+δ/2)}` (`orig_lift_sandwich`).
  The lifted statistic `L_j - tδ_j/2 = n^{-1/2} Σᵢ (x_ij - t(x_ij² - 1)/(2√n))` is a normalized
  sum of i.i.d. vectors of the form `(Y_J, Y_J² - 1)` (`origLift_eq`).
-/
import SelfNormalized.Section812InnerLevel

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

def origL (x : Rows n p) (j : Fin p) : ℝ := (∑ i, x i j) / Real.sqrt n
def origδ (x : Rows n p) (j : Fin p) : ℝ := (∑ i, x i j ^ 2) / n - 1

theorem orig_column_le_iff (x : Rows n p) (j : Fin p) (t : ℝ) (ht : 0 ≤ t) (hn : 0 < n) :
    column x j ≤ t ↔ origL x j ≤ t * Real.sqrt (1 + origδ x j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  set Q := ∑ i, x i j ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : 1 + origδ x j = Q / n := by unfold origδ; ring
  have hsq : Real.sqrt (Q / n) = Real.sqrt Q / Real.sqrt n := Real.sqrt_div' _ hn'.le
  unfold column origL
  rw [h1, hsq, mul_div_assoc', div_le_div_iff_of_pos_right hsn]
  rcases eq_or_lt_of_le hQ with h0 | hpos
  · have hall : ∀ i, x i j = 0 := by
      intro i
      have hle : x i j ^ 2 ≤ Q := Finset.single_le_sum (f := fun i => x i j ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← h0] at hle
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hle (sq_nonneg _))
    have hS : ∑ i, x i j = 0 := by simp [hall]
    rw [← h0, hS]; simp [ht]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]

theorem origδ_ge (x : Rows n p) (j : Fin p) (hn : 0 < n) : -1 ≤ origδ x j := by
  unfold origδ
  have : 0 ≤ (∑ i, x i j ^ 2) / n :=
    div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (Nat.cast_nonneg n)
  linarith

/-- **The lift sandwich for one original column.** -/
theorem orig_lift_sandwich (x : Rows n p) (j : Fin p) {t : ℝ} (ht : 0 ≤ t) (hn : 0 < n) :
    (origL x j ≤ t * (1 + origδ x j / 2) - t * origδ x j ^ 2 / 2 → column x j ≤ t) ∧
      (column x j ≤ t → origL x j ≤ t * (1 + origδ x j / 2)) := by
  rw [orig_column_le_iff x j t ht hn]
  obtain ⟨lo, hi⟩ := sqrt_sandwich (origδ_ge x j hn)
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left lo ht
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left hi ht
    linarith

/-- The lifted original row at threshold `t`: `V_ij = x_ij - t (x_ij² - 1)/(2√n)`. -/
def origRow (t : ℝ) (n : ℕ) (y : Vec p) : Vec p := fun j => y j - t * (y j ^ 2 - 1) / (2 * Real.sqrt n)

/-- The lifted statistic is a normalized sum of the lifted rows. -/
theorem origLift_eq (x : Rows n p) (j : Fin p) (t : ℝ) (hn : 0 < n) :
    origL x j - t * origδ x j / 2 = (∑ i, origRow t n (x i) j) / Real.sqrt n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsum : ∑ i, origRow t n (x i) j =
      (∑ i, x i j) - t * ((∑ i, x i j ^ 2) - n) / (2 * Real.sqrt n) := by
    unfold origRow
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp
  rw [hsum]
  unfold origL origδ
  set r := Real.sqrt n with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hn'
  have hn2 : (n : ℝ) = r ^ 2 := (Real.sq_sqrt hn'.le).symm
  rw [hn2]
  field_simp
  ring

end Section811
end OrdinaryWildThreeHalves
