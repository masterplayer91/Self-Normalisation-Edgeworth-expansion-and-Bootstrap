/-
  Outer W3: first-order expansion of the parent correlation `rho0 x j l` in row averages, with a
  quadratic remainder made of squared averages (ready for `outer_w3_generic`).
-/
import SelfNormalized.Section815OuterW3
import SelfNormalized.Section814CorrLin2
import SelfNormalized.Section812W3Sums

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

theorem sq3_le (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z)]

theorem sq_sub_le2 (x y : ℝ) : (x - y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x + y)]

/-- Real-variable form. `A` = average cross product, `P, Q` = average squares, `a, b` = means. -/
theorem corr_avg_lin {A P Q a b R : ℝ} (hR : |R| ≤ 1) (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hu : |(A - a * b) - R| ≤ 1 / 12) (hp : |(P - a ^ 2) - 1| ≤ 1 / 12)
    (hq : |(Q - b ^ 2) - 1| ≤ 1 / 12) :
    |(A - a * b) / sqrt ((P - a ^ 2) * (Q - b ^ 2)) - R -
        ((A - R) - R * ((P - 1) + (Q - 1)) / 2)| ≤
      192 * ((A - R) ^ 2 + (P - 1) ^ 2 + (Q - 1) ^ 2) + 400 * (a ^ 2 + b ^ 2) := by
  set δ := |(A - a * b) - R| + |(P - a ^ 2) - 1| + |(Q - b ^ 2) - 1|
  have hδ : δ ≤ 1 / 4 := by simp only [δ]; linarith
  have hu' : |(A - a * b) - R| ≤ δ := by
    simp only [δ]; linarith [abs_nonneg ((P - a ^ 2) - 1), abs_nonneg ((Q - b ^ 2) - 1)]
  have hp' : |(P - a ^ 2) - 1| ≤ δ := by
    simp only [δ]; linarith [abs_nonneg ((A - a * b) - R), abs_nonneg ((Q - b ^ 2) - 1)]
  have hq' : |(Q - b ^ 2) - 1| ≤ δ := by
    simp only [δ]; linarith [abs_nonneg ((A - a * b) - R), abs_nonneg ((P - a ^ 2) - 1)]
  have h := Section811.corr_lin2 hR hu' hp' hq' hδ
  -- the linear part differs from the target linear part by mean terms
  have e : ((A - a * b) - R - R * (((P - a ^ 2) - 1) + ((Q - b ^ 2) - 1)) / 2) =
      ((A - R) - R * ((P - 1) + (Q - 1)) / 2) + (-(a * b) + R * (a ^ 2 + b ^ 2) / 2) := by ring
  rw [e] at h
  have hmean : |-(a * b) + R * (a ^ 2 + b ^ 2) / 2| ≤ a ^ 2 + b ^ 2 := by
    have h1 : |a * b| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_mul]; nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]
    have h2 : |R * (a ^ 2 + b ^ 2) / 2| ≤ (a ^ 2 + b ^ 2) / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ a ^ 2 + b ^ 2)]
      have : |R| * (a ^ 2 + b ^ 2) ≤ 1 * (a ^ 2 + b ^ 2) :=
        mul_le_mul_of_nonneg_right hR (by positivity)
      norm_num at this ⊢; linarith
    calc |-(a * b) + R * (a ^ 2 + b ^ 2) / 2| ≤ |-(a * b)| + |R * (a ^ 2 + b ^ 2) / 2| :=
          abs_add _ _
      _ ≤ _ := by rw [abs_neg]; linarith
  -- δ² bound
  have hδ2 : δ ^ 2 ≤ 6 * ((A - R) ^ 2 + (P - 1) ^ 2 + (Q - 1) ^ 2) + 12 * (a ^ 2 + b ^ 2) := by
    have h3 : δ ^ 2 ≤ 3 * (((A - a * b) - R) ^ 2 + ((P - a ^ 2) - 1) ^ 2 + ((Q - b ^ 2) - 1) ^ 2) := by
      have := sq3_le |(A - a * b) - R| |(P - a ^ 2) - 1| |(Q - b ^ 2) - 1|
      simpa only [δ, sq_abs] using this
    have ha2 : a ^ 2 ≤ 1 := by
      have := abs_le.mp ha; nlinarith
    have hb2 : b ^ 2 ≤ 1 := by
      have := abs_le.mp hb; nlinarith
    have hab : (a * b) ^ 2 ≤ a ^ 2 := by
      rw [mul_pow]; exact mul_le_of_le_one_right (sq_nonneg a) hb2
    have t1 := sq_sub_le2 (A - R) (a * b)
    have t2 := sq_sub_le2 (P - 1) (a ^ 2)
    have t3 := sq_sub_le2 (Q - 1) (b ^ 2)
    have t4 : (a ^ 2) ^ 2 ≤ a ^ 2 := by rw [sq (a ^ 2)]; exact mul_le_of_le_one_left (sq_nonneg a) ha2
    have t5 : (b ^ 2) ^ 2 ≤ b ^ 2 := by rw [sq (b ^ 2)]; exact mul_le_of_le_one_left (sq_nonneg b) hb2
    have e1 : (A - a * b) - R = (A - R) - a * b := by ring
    have e2 : (P - a ^ 2) - 1 = (P - 1) - a ^ 2 := by ring
    have e3 : (Q - b ^ 2) - 1 = (Q - 1) - b ^ 2 := by ring
    rw [e1, e2, e3] at h3
    calc δ ^ 2 ≤ 3 * ((A - R - a * b) ^ 2 + (P - 1 - a ^ 2) ^ 2 + (Q - 1 - b ^ 2) ^ 2) := h3
      _ ≤ 3 * ((2 * (A - R) ^ 2 + 2 * (a * b) ^ 2) + (2 * (P - 1) ^ 2 + 2 * (a ^ 2) ^ 2) +
          (2 * (Q - 1) ^ 2 + 2 * (b ^ 2) ^ 2)) := by gcongr
      _ ≤ _ := by linarith [sq_nonneg b, sq_nonneg a, hab, t4, t5]
  have hsplit : (A - a * b) / sqrt ((P - a ^ 2) * (Q - b ^ 2)) - R -
      ((A - R) - R * ((P - 1) + (Q - 1)) / 2) =
      ((A - a * b) / sqrt ((P - a ^ 2) * (Q - b ^ 2)) - R -
        (((A - R) - R * ((P - 1) + (Q - 1)) / 2) + (-(a * b) + R * (a ^ 2 + b ^ 2) / 2))) +
      (-(a * b) + R * (a ^ 2 + b ^ 2) / 2) := by ring
  rw [hsplit]
  have := (abs_add _ _).trans (add_le_add h hmean)
  have hab0 : 0 ≤ a ^ 2 + b ^ 2 := by positivity
  clear_value δ
  linarith [hδ2, hab0, this]

theorem Q0_avg {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p) :
    Section811.Q0 x j l / n = (∑ i, x i j * x i l) / n - ((∑ i, x i j) / n) * ((∑ i, x i l) / n) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold Section811.Q0 Section811.dev
  have e : ∀ i, (x i j - (∑ k, x k j) / n) * (x i l - (∑ k, x k l) / n) =
      x i j * x i l - x i j * ((∑ k, x k l) / n) - (∑ k, x k j) / n * x i l +
        (∑ k, x k j) / n * ((∑ k, x k l) / n) := fun i => by ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

theorem rho0_eq_avg {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p) :
    Section811.rho0 x j l = (Section811.Q0 x j l / n) /
      sqrt ((Section811.Q0 x j j / n) * (Section811.Q0 x l l / n)) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  unfold Section811.rho0
  have e : (Section811.Q0 x j j / n) * (Section811.Q0 x l l / n) =
      (Section811.Q0 x j j * Section811.Q0 x l l) / (n : ℝ) ^ 2 := by ring
  rw [e, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn0.le]
  by_cases h0 : sqrt (Section811.Q0 x j j * Section811.Q0 x l l) = 0
  · rw [h0]; simp
  · field_simp

/-- **Parent correlation in row averages.** -/
theorem rho0_lin {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p) {R : ℝ} (hR : |R| ≤ 1)
    (ha : |(∑ i, x i j) / n| ≤ 1) (hb : |(∑ i, x i l) / n| ≤ 1)
    (hu : |Section811.Q0 x j l / n - R| ≤ 1 / 12) (hp : |Section811.Q0 x j j / n - 1| ≤ 1 / 12)
    (hq : |Section811.Q0 x l l / n - 1| ≤ 1 / 12) :
    |Section811.rho0 x j l - R - (((∑ i, x i j * x i l) / n - R) -
        R * (((∑ i, x i j ^ 2) / n - 1) + ((∑ i, x i l ^ 2) / n - 1)) / 2)| ≤
      192 * (((∑ i, x i j * x i l) / n - R) ^ 2 + ((∑ i, x i j ^ 2) / n - 1) ^ 2 +
        ((∑ i, x i l ^ 2) / n - 1) ^ 2) +
      400 * (((∑ i, x i j) / n) ^ 2 + ((∑ i, x i l) / n) ^ 2) := by
  have e1 := Q0_avg hn x j l
  have e2 := Q0_avg hn x j j
  have e3 := Q0_avg hn x l l
  have sq : ∀ c : Fin p, (∑ i, x i c * x i c) = ∑ i, x i c ^ 2 := fun c => by simp [sq]
  rw [sq] at e2 e3
  rw [rho0_eq_avg hn, e1, e2, e3]
  rw [e1] at hu; rw [e2] at hp; rw [e3] at hq
  rw [show ((∑ i, x i j) / n) * ((∑ i, x i j) / n) = ((∑ i, x i j) / n) ^ 2 by ring] at hp ⊢
  rw [show ((∑ i, x i l) / n) * ((∑ i, x i l) / n) = ((∑ i, x i l) / n) ^ 2 by ring] at hq ⊢
  exact corr_avg_lin hR ha hb hu hp hq

end Section813
end OrdinaryWildThreeHalves
