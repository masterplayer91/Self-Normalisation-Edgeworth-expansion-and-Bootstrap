/-
  §8.11, the self-normalization lift. For a parent `x` put `d_ij = x_ij - x̄_j` and, for the
  multipliers `w`, `N_j = Σ wᵢ d_ij`, `Q_j = Σ wᵢ² d_ij²`, so `column (resample x w) j = N_j/√Q_j`.
  With a scale `s_j > 0` let `L_j = N_j/(√n s_j)` (linear in `w`) and
  `δ_j = Q_j/(n s_j²) - 1` (linear in `w²`). Then
  * `column_resample_eq`: `column (resample x w) j = N_j/√Q_j`;
  * `column_le_iff_lift`: for `t ≥ 0`, `column ≤ t ↔ L_j ≤ t √(1+δ_j)` (exact; also when `Q_j = 0`);
  * `sqrt_sandwich`: `1 + δ/2 - δ²/2 ≤ √(1+δ) ≤ 1 + δ/2` for `δ ≥ -1`;
  * `column_lift_sandwich`: for `t ≥ 0`,
    `{L ≤ t(1+δ/2) - tδ²/2} ⊆ {column ≤ t} ⊆ {L ≤ t(1+δ/2)}`;
  * `exceed_lift_sandwich`: the same for the exceedance intersections used by the sieve, with
    the gap contained in the strip `|L_j - t(1+δ_j/2)| ≤ tδ_j²/2` of some `j ∈ J`.
  The statistic `L_j - tδ_j/2` is the linear-plus-quadratic form of (W6): the (W, W²−1) lift.
-/
import SelfNormalized.Section812Glue

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

def dev (x : Rows n p) (i : Fin n) (j : Fin p) : ℝ := x i j - (∑ k, x k j) / n
def numer (x : Rows n p) (w : Vec n) (j : Fin p) : ℝ := ∑ i, w i * dev x i j
def quadr (x : Rows n p) (w : Vec n) (j : Fin p) : ℝ := ∑ i, w i ^ 2 * dev x i j ^ 2
def linStat (x : Rows n p) (s : Fin p → ℝ) (w : Vec n) (j : Fin p) : ℝ :=
  numer x w j / (Real.sqrt n * s j)
def quadDev (x : Rows n p) (s : Fin p → ℝ) (w : Vec n) (j : Fin p) : ℝ :=
  quadr x w j / (n * s j ^ 2) - 1

theorem column_resample_eq (x : Rows n p) (w : Vec n) (j : Fin p) :
    column (resample x w) j = numer x w j / Real.sqrt (quadr x w j) := by
  unfold column resample numer quadr dev
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem column_le_iff_lift (x : Rows n p) (s : Fin p → ℝ) (w : Vec n) (j : Fin p) (t : ℝ)
    (ht : 0 ≤ t) (hn : 0 < n) (hs : 0 < s j) :
    column (resample x w) j ≤ t ↔ linStat x s w j ≤ t * Real.sqrt (1 + quadDev x s w j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hc : 0 < Real.sqrt n * s j := mul_pos (Real.sqrt_pos.mpr hn') hs
  have hQ : 0 ≤ quadr x w j := Finset.sum_nonneg fun i _ => by positivity
  have h1 : 1 + quadDev x s w j = quadr x w j / (n * s j ^ 2) := by unfold quadDev; ring
  have hsq : Real.sqrt (quadr x w j / (n * s j ^ 2)) = Real.sqrt (quadr x w j) / (Real.sqrt n * s j) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_mul hn'.le, Real.sqrt_sq hs.le]
  rw [column_resample_eq, h1, hsq, linStat, mul_div_assoc', div_le_div_iff_of_pos_right hc]
  rcases eq_or_lt_of_le hQ with h0 | hpos
  · -- `Q = 0` forces `N = 0`
    have hall : ∀ i, w i * dev x i j = 0 := by
      intro i
      have hle : (w i * dev x i j) ^ 2 ≤ quadr x w j := by
        unfold quadr
        have := Finset.single_le_sum (f := fun i => w i ^ 2 * dev x i j ^ 2)
          (fun i _ => by positivity) (Finset.mem_univ i)
        simpa [mul_pow] using this
      rw [← h0] at hle
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp (le_antisymm hle (sq_nonneg _))
    have hN : numer x w j = 0 := by unfold numer; simp [hall]
    rw [← h0, hN]; simp [ht]
  · rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos)]

theorem sqrt_sandwich {δ : ℝ} (hδ : -1 ≤ δ) :
    1 + δ / 2 - δ ^ 2 / 2 ≤ Real.sqrt (1 + δ) ∧ Real.sqrt (1 + δ) ≤ 1 + δ / 2 := by
  have h0 : 0 ≤ 1 + δ := by linarith
  constructor
  · rcases le_or_lt (1 + δ / 2 - δ ^ 2 / 2) 0 with h | h
    · exact h.trans (Real.sqrt_nonneg _)
    · apply Real.le_sqrt_of_sq_le
      nlinarith [sq_nonneg δ, sq_nonneg (δ + 1), mul_nonneg h0 (sq_nonneg δ)]
  · apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith [sq_nonneg δ]

theorem quadDev_ge (x : Rows n p) (s : Fin p → ℝ) (w : Vec n) (j : Fin p) (hn : 0 < n)
    (hs : 0 < s j) : -1 ≤ quadDev x s w j := by
  unfold quadDev
  have : 0 ≤ quadr x w j / (n * s j ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun i _ => by positivity) (by positivity)
  linarith

/-- **The lift sandwich for one column.** -/
theorem column_lift_sandwich (x : Rows n p) (s : Fin p → ℝ) (w : Vec n) (j : Fin p) {t : ℝ}
    (ht : 0 ≤ t) (hn : 0 < n) (hs : 0 < s j) :
    (linStat x s w j ≤ t * (1 + quadDev x s w j / 2) - t * quadDev x s w j ^ 2 / 2 →
        column (resample x w) j ≤ t) ∧
      (column (resample x w) j ≤ t → linStat x s w j ≤ t * (1 + quadDev x s w j / 2)) := by
  rw [column_le_iff_lift x s w j t ht hn hs]
  obtain ⟨lo, hi⟩ := sqrt_sandwich (quadDev_ge x s w j hn hs)
  constructor
  · intro h
    have := mul_le_mul_of_nonneg_left lo ht
    linarith
  · intro h
    have := mul_le_mul_of_nonneg_left hi ht
    linarith

/-- **Exceedance intersections under the lift.** The fitted exceedance event of `J` lies between
the two lifted exceedance events; their difference lies in the union of the strips. -/
theorem exceed_lift_sandwich (x : Rows n p) (s : Fin p → ℝ) (J : Finset (Fin p)) {t : ℝ}
    (ht : 0 ≤ t) (hn : 0 < n) (hs : ∀ j, 0 < s j) (w : Vec n) :
    ((∀ j ∈ J, t * (1 + quadDev x s w j / 2) < linStat x s w j) →
        ∀ j ∈ J, t < column (resample x w) j) ∧
      ((∀ j ∈ J, t < column (resample x w) j) →
        ∀ j ∈ J, t * (1 + quadDev x s w j / 2) - t * quadDev x s w j ^ 2 / 2 < linStat x s w j) ∧
      ((∀ j ∈ J, t < column (resample x w) j) →
        ¬ (∀ j ∈ J, t * (1 + quadDev x s w j / 2) < linStat x s w j) →
        ∃ j ∈ J, |linStat x s w j - t * (1 + quadDev x s w j / 2)| ≤
          t * quadDev x s w j ^ 2 / 2) := by
  have side := fun j => column_lift_sandwich x s w j ht hn (hs j)
  refine ⟨fun h j hj => ?_, fun h j hj => ?_, fun h hn' => ?_⟩
  · by_contra hc; push_neg at hc
    exact absurd ((side j).2 hc) (not_le.mpr (h j hj))
  · by_contra hc; push_neg at hc
    exact absurd ((side j).1 hc) (not_le.mpr (h j hj))
  · push_neg at hn'
    obtain ⟨j, hj, hle⟩ := hn'
    refine ⟨j, hj, abs_le.mpr ⟨?_, by linarith [sq_nonneg (quadDev x s w j), mul_nonneg ht (sq_nonneg (quadDev x s w j))]⟩⟩
    have hlow : ¬ (linStat x s w j ≤ t * (1 + quadDev x s w j / 2) - t * quadDev x s w j ^ 2 / 2) :=
      fun hc => absurd ((side j).1 hc) (not_le.mpr (h j hj))
    push_neg at hlow
    linarith

end Section811
end OrdinaryWildThreeHalves
