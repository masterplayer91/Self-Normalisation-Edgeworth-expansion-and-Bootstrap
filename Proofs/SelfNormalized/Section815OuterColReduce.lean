/-
  Reduction of the outer crossing with a common shift to per-column moved sums.

  `origL = column · √(1+δ)` exactly, so `|column − v| ≤ ε` gives
  `|origL − v(1+δ/2)| ≤ ε(1+|δ|/2) + |v|δ²/2`; with `v = u − Hc` this is
  `|outerStat_u,Hc − u| ≤ ε(1+|δ|/2) + |u − Hc|δ²/2 + |Hc δ|/2`.
-/
import SelfNormalized.Section812OuterMoved

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

theorem origL_eq_column (x : Rows n p) (j : Fin p) (hn : 0 < n) :
    origL x j = column x j * Real.sqrt (1 + origδ x j) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn'
  set Q := ∑ i, x i j ^ 2
  have hQ : 0 ≤ Q := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h1 : 1 + origδ x j = Q / n := by unfold origδ; ring
  have hsq : Real.sqrt (Q / n) = Real.sqrt Q / Real.sqrt n := Real.sqrt_div' _ hn'.le
  unfold column origL
  rw [h1, hsq]
  rcases eq_or_lt_of_le hQ with h0 | hpos
  · have hall : ∀ i, x i j = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (x i j))).1 h0.symm i
        (Finset.mem_univ _)
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    simp [hall]
  · have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hpos
    field_simp
    rw [mul_assoc]

/-- **Per-column form of a shifted crossing.** -/
theorem cross_col_bound (x : Rows n p) (j : Fin p) (hn : 0 < n) (u Hc ε : ℝ)
    (h : |column x j - (u - Hc)| ≤ ε) :
    |outerStat u (fun _ => Hc) x j - u| ≤
      ε * (1 + |origδ x j| / 2) + |u - Hc| * origδ x j ^ 2 / 2 + |Hc * origδ x j| / 2 := by
  set δ := origδ x j
  have hδ := origδ_ge x j hn
  obtain ⟨lo, hi⟩ := sqrt_sandwich hδ
  have hsq0 : 0 ≤ Real.sqrt (1 + δ) := Real.sqrt_nonneg _
  have hL := origL_eq_column x j hn
  have hstat : outerStat u (fun _ => Hc) x j = origL x j - u * δ / 2 + Hc := by
    unfold outerStat; rw [← origLift_eq x j u hn]
  set v := u - Hc
  -- |origL − v√(1+δ)| ≤ ε √(1+δ)
  have h1 : |origL x j - v * Real.sqrt (1 + δ)| ≤ ε * Real.sqrt (1 + δ) := by
    rw [hL, ← sub_mul, abs_mul, abs_of_nonneg hsq0]
    exact mul_le_mul_of_nonneg_right h hsq0
  have hε : 0 ≤ ε := (abs_nonneg _).trans h
  have h2 : ε * Real.sqrt (1 + δ) ≤ ε * (1 + |δ| / 2) := by
    refine mul_le_mul_of_nonneg_left (hi.trans ?_) hε
    have := le_abs_self δ; linarith
  have h3 : |v * Real.sqrt (1 + δ) - v * (1 + δ / 2)| ≤ |v| * δ ^ 2 / 2 := by
    rw [← mul_sub, abs_mul]
    have : |Real.sqrt (1 + δ) - (1 + δ / 2)| ≤ δ ^ 2 / 2 := by
      rw [abs_le]; constructor <;> linarith
    calc |v| * |Real.sqrt (1 + δ) - (1 + δ / 2)| ≤ |v| * (δ ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |v| * δ ^ 2 / 2 := by ring
  have e : outerStat u (fun _ => Hc) x j - u =
      (origL x j - v * Real.sqrt (1 + δ)) + (v * Real.sqrt (1 + δ) - v * (1 + δ / 2)) -
        Hc * δ / 2 := by
    rw [hstat]; simp only [v]; ring
  rw [e]
  have h4 : |Hc * δ / 2| = |Hc * δ| / 2 := by rw [abs_div, abs_two]
  calc _ ≤ |(origL x j - v * Real.sqrt (1 + δ)) + (v * Real.sqrt (1 + δ) - v * (1 + δ / 2))| +
        |Hc * δ / 2| := abs_sub _ _
    _ ≤ |origL x j - v * Real.sqrt (1 + δ)| + |v * Real.sqrt (1 + δ) - v * (1 + δ / 2)| +
        |Hc * δ / 2| := by gcongr; exact abs_add _ _
    _ ≤ _ := by rw [h4]; linarith

/-- **Shifted crossing ⊆ union of per-column moved crossings.** -/
theorem cross_subset_cols [NeZero p] (hn : 0 < n) (u : ℝ) (Hc ε : Rows n p → ℝ) :
    {x : Rows n p | |score x + Hc x - u| ≤ ε x} ⊆
      ⋃ j, {x | |outerStat u (fun y => Hc y) x j - u| ≤
        ε x * (1 + |origδ x j| / 2) + |u - Hc x| * origδ x j ^ 2 / 2 +
          |Hc x * origδ x j| / 2} := by
  intro x hx
  simp only [Set.mem_setOf_eq] at hx
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin p)) (column x)
  have hsc : score x = column x j := hj
  refine Set.mem_iUnion.2 ⟨j, ?_⟩
  simp only [Set.mem_setOf_eq]
  have h : |column x j - (u - Hc x)| ≤ ε x := by
    rw [← hsc, show score x - (u - Hc x) = score x + Hc x - u by ring]; exact hx
  have := cross_col_bound x j hn u (Hc x) (ε x) h
  have e : outerStat u (fun y => Hc y) x j = outerStat u (fun _ => Hc x) x j := rfl
  rw [e]; exact this

end Section811
end OrdinaryWildThreeHalves
