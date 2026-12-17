/-
  Data-level (W4) strip on a set `S` of columns: the hypotheses of `stripMax_W4_resample` are only
  needed for `j ∈ S`. For unmarked columns (all entries at most `τ₂` in absolute value) the entry
  bound `dmax = 4τ₂²` is automatic.
-/
import SelfNormalized.Section814Energy

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- **(W4) strip at the maximum for resampled data**, on the good multiplier set, with data-level
sizes `M_j = 16B² dmax_j/D_j` and `m₄_j = 128B⁴Σd⁴/D_j² + 8/n`, and the Gaussian region
`Ξ_j = u₁/√M_j`. -/
theorem stripMax_W4_resample_on {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (x : Rows n p) (w : Vec n) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    (hD : ∀ j ∈ S, 0 < ∑ i, dev x i j ^ 2) (dmax : Fin p → ℝ) (hdmax : ∀ j ∈ S, ∀ i, dev x i j ^ 2 ≤ dmax j)
    {c u₁ T₀ : ℝ} (hs : 0 < s) (hc : 0 < c) (hu₁ : 0 < u₁)
    (hw : ∀ i, |w i| ≤ B) (hQ : ∀ j ∈ S, |quadQ (colA x j) w| ≤ 1 / 2)
    (hL : ∀ j ∈ S, |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hMpos : ∀ j ∈ S, 0 < 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
    (hM4 : ∀ j ∈ S, 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2) ≤ 1 / 4)
    (hT₀ : ∀ j ∈ S, s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) ≤ T₀)
    (hτB : ∀ j ∈ S, s * Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * B ≤ 1)
    (hsM : ∀ j ∈ S, 2 * s ^ 2 * (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)) * (B ^ 2 + 1) ≤ 1 / 2) :
    stripMax ν (resample x w) s S ≤ ∑ j ∈ S, w4Col B s c
      (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))
      (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)
      (u₁ / Real.sqrt (16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set M : Fin p → ℝ := fun j => 16 * B ^ 2 * dmax j / (∑ i, dev x i j ^ 2)
  have hgood : ∀ j ∈ S, (∑ i, dev x i j ^ 2) / 4 ≤ ∑ i, dev (resample x w) i j ^ 2 :=
    fun j hj => resample_norm_good x j hn (hD j hj) w (hQ j hj) (hL j hj)
  have hDr : ∀ j ∈ S, 0 < ∑ i, dev (resample x w) i j ^ 2 := fun j hj =>
    (div_pos (hD j hj) (by norm_num)).trans_le (hgood j hj)
  have hMa : ∀ j ∈ S, ∀ i, colA (resample x w) j i ^ 2 ≤ M j := fun j hj i => by
    have := colA_resample_sq_le x w j hn hw (hdmax j hj) (div_pos (hD j hj) (by norm_num)) (hgood j hj) i
    refine this.trans (le_of_eq ?_)
    simp only [M]; field_simp; ring
  have habs : ∀ j ∈ S, ∀ i, |colA (resample x w) j i| ≤ Real.sqrt (M j) := fun j hj i => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (hMa j hj i)
  refine stripMax_W4 ν weights hB (resample x w) s S hn (fun j hj => hDr j hj) M
    (fun j => 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)
    (fun j => u₁ / Real.sqrt (M j)) hs hc hu₁ (fun j _ => by positivity)
    (fun j _ => by
      have : 0 ≤ 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 := by positivity
      have : 0 < 8 / (n : ℝ) := by positivity
      linarith)
    hMpos (fun j hj i => hMa j hj i) hM4
    (fun j hj => colA_resample_quart_le x w j hn hw (hD j hj) (hgood j hj) (hL j hj))
    hdampT
    (fun j hj i => by
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_left (habs j hj i) hs.le).trans (hT₀ j hj))
    (fun j hj i => by
      have hMj := hMpos j hj
      have hsq : 0 < Real.sqrt (M j) := Real.sqrt_pos.mpr hMj
      rw [div_pow, Real.sq_sqrt hMj.le, div_mul_eq_mul_div, div_le_iff₀ hMj]
      exact mul_le_mul_of_nonneg_left (hMa j hj i) (sq_nonneg _))
    (fun j hj i => by
      rw [abs_mul, abs_of_pos hs]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (habs j hj i) hs.le) hB).trans
        (hτB j hj))
    hsM

/-- Unmarked columns have `dev² ≤ 4τ²`. -/
theorem dev_sq_le_of_unmarked {p : ℕ} (x : Rows n p) (j : Fin p) {τ : ℝ}
    (h : ∀ i, |x i j| ≤ τ) (i : Fin n) : dev x i j ^ 2 ≤ 4 * τ ^ 2 := by
  have hτ : 0 ≤ τ := (abs_nonneg _).trans (h i)
  have hm : |(∑ k, x k j) / n| ≤ τ := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; simp [hτ]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_div, abs_of_pos hn', div_le_iff₀ hn']
    calc |∑ k, x k j| ≤ ∑ k, |x k j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin n, τ := sum_le_sum fun k _ => h k
      _ = τ * n := by simp [mul_comm]
  have hd : |dev x i j| ≤ 2 * τ := by
    unfold dev
    calc |x i j - (∑ k, x k j) / n| ≤ |x i j| + |(∑ k, x k j) / n| := abs_sub _ _
      _ ≤ 2 * τ := by linarith [h i]
  calc dev x i j ^ 2 = |dev x i j| ^ 2 := (sq_abs _).symm
    _ ≤ (2 * τ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    _ = 4 * τ ^ 2 := by ring

/-- **Strip at the maximum over unmarked, energetic columns, clean form.** With every column of `S`
unmarked (`|x i j| ≤ τ₂`) and of energy at least `n e₀`, and `M̄ = 64 B² τ₂² / (n e₀)`, `m̄ ≥ m₄ j`:
`stripMax ≤ |S| (4 e^{-1/(16A²M̄)} + 4 e^{K_B} e^{-s²/2} (C_c s(1+s²) m̄ + e^{-c u₁²/(4M̄)}))`. -/
theorem stripMax_unmarked {p : ℕ} (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hB : 0 < B) (x : Rows n p) (w : Vec n) (s : ℝ) (S : Finset (Fin p)) (hn : 0 < n)
    {τ₂ e₀ c u₁ T₀ mb : ℝ} (hτ₂ : 0 < τ₂) (he₀ : 0 < e₀)
    (hun : ∀ j ∈ S, ∀ i, |x i j| ≤ τ₂) (hen : ∀ j ∈ S, n * e₀ ≤ ∑ i, dev x i j ^ 2)
    (hs : 1 ≤ s) (hc : 0 < c) (hu₁ : 0 < u₁)
    (hw : ∀ i, |w i| ≤ B) (hQ : ∀ j ∈ S, |quadQ (colA x j) w| ≤ 1 / 2)
    (hL : ∀ j ∈ S, |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hM4 : 64 * B ^ 2 * τ₂ ^ 2 / (n * e₀) ≤ 1 / 4)
    (hT₀ : s * Real.sqrt (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)) ≤ T₀)
    (hτB : s * Real.sqrt (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)) * B ≤ 1)
    (hsM : 2 * s ^ 2 * (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)) * (B ^ 2 + 1) ≤ 1 / 2)
    (hmb : ∀ j ∈ S, 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n ≤ mb)
    (h3 : s ^ 3 * Real.sqrt mb ≤ 1) :
    stripMax ν (resample x w) s S ≤ S.card * (4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 *
        (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀)))))) +
      4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) *
        (w4Cc B c * (s * (1 + s ^ 2) * mb) +
          Real.exp (-(c * (u₁ ^ 2 / (64 * B ^ 2 * τ₂ ^ 2 / (n * e₀))) / 4)))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set Mb := 64 * B ^ 2 * τ₂ ^ 2 / (n * e₀) with hMbd
  have hMb : 0 < Mb := by positivity
  have hD : ∀ j ∈ S, 0 < ∑ i, dev x i j ^ 2 := fun j hj => (by positivity : (0:ℝ) < n * e₀).trans_le (hen j hj)
  set M : Fin p → ℝ := fun j => 16 * B ^ 2 * (4 * τ₂ ^ 2) / (∑ i, dev x i j ^ 2)
  have hMle : ∀ j ∈ S, M j ≤ Mb := fun j hj => by
    simp only [M, hMbd]
    rw [show 16 * B ^ 2 * (4 * τ₂ ^ 2) = 64 * B ^ 2 * τ₂ ^ 2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (hen j hj)
  have hMpos : ∀ j ∈ S, 0 < M j := fun j hj => by simp only [M]; have := hD j hj; positivity
  have hsq : ∀ j ∈ S, Real.sqrt (M j) ≤ Real.sqrt Mb := fun j hj => Real.sqrt_le_sqrt (hMle j hj)
  have hs0 : 0 < s := by linarith
  have h1 := stripMax_W4_resample_on ν weights hB.le x w s S hn hD (fun _ => 4 * τ₂ ^ 2)
    (fun j hj i => dev_sq_le_of_unmarked x j (hun j hj) i) hs0 hc hu₁ hw hQ hL hdampT
    hMpos (fun j hj => (hMle j hj).trans hM4)
    (fun j hj => (mul_le_mul_of_nonneg_left (hsq j hj) hs0.le).trans hT₀)
    (fun j hj => (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hsq j hj) hs0.le)
      hB.le).trans hτB)
    (fun j hj => by
      have : 2 * s ^ 2 * M j * (B ^ 2 + 1) ≤ 2 * s ^ 2 * Mb * (B ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMle j hj) (by positivity))
          (by positivity)
      exact this.trans hsM)
  refine h1.trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun j hj => ?_
  have hm4j : 0 ≤ 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n := by
    have : 0 ≤ 128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 := by positivity
    have : 0 ≤ 8 / (n : ℝ) := by positivity
    linarith
  have h3j : s ^ 3 * Real.sqrt (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 +
      8 / n) ≤ 1 :=
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hmb j hj)) (by positivity)).trans h3
  refine (w4Col_le hB.le hc hs hm4j h3j).trans ?_
  have hMj := hMpos j hj
  have hA : 0 < (B ^ 2 + 1) ^ 2 := by positivity
  have e1 : Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M j)))) ≤
      Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * Mb)))) := by
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply one_div_le_one_div_of_le (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMle j hj) hA.le) (by norm_num)
  have hΞ : (u₁ / Real.sqrt (M j)) ^ 2 = u₁ ^ 2 / M j := by
    rw [div_pow, Real.sq_sqrt hMj.le]
  have e2 : Real.exp (-(c * (u₁ / Real.sqrt (M j)) ^ 2 / 4)) ≤
      Real.exp (-(c * (u₁ ^ 2 / Mb) / 4)) := by
    rw [hΞ]
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact div_le_div_of_nonneg_left (sq_nonneg _) hMj (hMle j hj)
  have hCc : 0 ≤ w4Cc B c := by unfold w4Cc; positivity
  have e3 : w4Cc B c * (s * (1 + s ^ 2) *
      (128 * B ^ 4 * (∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2 + 8 / n)) ≤
      w4Cc B c * (s * (1 + s ^ 2) * mb) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hmb j hj) (by positivity)) hCc
  have hk : 0 ≤ 4 * Real.exp (w4K B) * Real.exp (-(s ^ 2 / 2)) := by positivity
  have := mul_le_mul_of_nonneg_left (add_le_add e3 e2) hk
  have := mul_le_mul_of_nonneg_left e1 (by norm_num : (0:ℝ) ≤ 4)
  simp only [M] at *
  linarith

end Section811
end OrdinaryWildThreeHalves
