/-
  §8.11, Lemma 8.11.1: the common Gram event for the moderate rows.

  Proved here, with no `sorry`:
  * `chernoff_bounded`: an exponential (Bernstein-type) tail for sums of i.i.d. bounded rows;
  * `gram_truncation_tail`, `gram_truncated_lower`: `E[(uᵀB)² 1{‖B‖ > H}] ≤ ‖u‖² d² M₀/H²`, hence
    the truncated row keeps half the population Gram constant when `H² ≥ 2 d² M₀/κ₀`;
  * `gram_quadratic_deviation`: an entrywise Gram deviation `δ` moves every quadratic form by at
    most `δ d ‖u‖²` (`‖u‖₁² ≤ d ‖u‖²`);
  * `gram_deletion`: removing rows with `D'ᵢ > t` lowers the fitted Gram form by at most
    `A² ‖y‖² Σ D'/t`.
-/
import SelfNormalized.DoubleWild

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem integrable_of_bound' {β : Type*} [MeasurableSpace β] {μ : Measure β} [IsFiniteMeasure μ]
    {f : β → ℝ} (fm : Measurable f) (C : ℝ) (h : ∀ y, |f y| ≤ C) : Integrable f μ :=
  (integrable_const C).mono' fm.aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact h y)

theorem sample_prod_integral {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {n : ℕ}
    (F : Fin n → α → ℝ) :
    (∫ x, ∏ i, F i (x i) ∂sample P n) = ∏ i, ∫ y, F i y ∂(P : Measure α) := by
  let ms : ∀ _ : Fin n, MeasureSpace α := fun _ => ⟨(P : Measure α)⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => α) F ms
    (fun _ => inferInstanceAs (SigmaFinite (P : Measure α)))

/-- One-row exponential moment: for `|λ Z| ≤ 1`, `E Z = 0`, `E Z² ≤ v`, `E e^{λZ} ≤ e^{λ² v}`. -/
theorem row_exp_moment {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (Z : α → ℝ)
    (Zm : Measurable Z) {c v lam : ℝ} (cap : ∀ y, |Z y| ≤ c) (hc : lam * c ≤ 1) (hlam : 0 ≤ lam)
    (mean : (∫ y, Z y ∂(P : Measure α)) = 0) (var : (∫ y, Z y ^ 2 ∂(P : Measure α)) ≤ v) :
    (∫ y, exp (lam * Z y) ∂(P : Measure α)) ≤ exp (lam ^ 2 * v) := by
  set μ : Measure α := (P : Measure α)
  have small : ∀ y, |lam * Z y| ≤ 1 := fun y => by
    rw [abs_mul, abs_of_nonneg hlam]
    exact (mul_le_mul_of_nonneg_left (cap y) hlam).trans hc
  have pt : ∀ y, exp (lam * Z y) ≤ 1 + lam * Z y + lam ^ 2 * Z y ^ 2 := fun y => by
    have := Real.abs_exp_sub_one_sub_id_le (small y)
    have h2 := (abs_le.mp this).2
    nlinarith [h2]
  have Zi : Integrable Z μ := by
    exact integrable_of_bound' Zm c cap
  have Z2i : Integrable (fun y => Z y ^ 2) μ := by
    refine integrable_of_bound' (Zm.pow_const 2) (c ^ 2) fun y => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (cap y) 2
  have Ei : Integrable (fun y => exp (lam * Z y)) μ := by
    refine integrable_of_bound' (by fun_prop) (exp 1) fun y => ?_
    rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((le_abs_self _).trans (small y))
  have rhs_i : Integrable (fun y => 1 + lam * Z y + lam ^ 2 * Z y ^ 2) μ :=
    ((integrable_const 1).add (Zi.const_mul lam)).add (Z2i.const_mul (lam ^ 2))
  calc (∫ y, exp (lam * Z y) ∂μ) ≤ ∫ y, (1 + lam * Z y + lam ^ 2 * Z y ^ 2) ∂μ :=
        integral_mono Ei rhs_i pt
    _ = 1 + lam * (∫ y, Z y ∂μ) + lam ^ 2 * ∫ y, Z y ^ 2 ∂μ := by
        have i1 : Integrable (fun y => 1 + lam * Z y) μ := (integrable_const 1).add (Zi.const_mul lam)
        have i2 : Integrable (fun y => lam ^ 2 * Z y ^ 2) μ := Z2i.const_mul _
        have e1 : (∫ y, (1 + lam * Z y + lam ^ 2 * Z y ^ 2) ∂μ) =
            (∫ y, (1 + lam * Z y) ∂μ) + ∫ y, lam ^ 2 * Z y ^ 2 ∂μ := integral_add i1 i2
        have e2 : (∫ y, (1 + lam * Z y) ∂μ) = (∫ _y, (1 : ℝ) ∂μ) + ∫ y, lam * Z y ∂μ :=
          integral_add (integrable_const 1) (Zi.const_mul lam)
        rw [e1, e2, integral_const_mul, integral_const_mul]
        simp
    _ ≤ 1 + lam ^ 2 * v := by
        rw [mean]; nlinarith [mul_le_mul_of_nonneg_left var (sq_nonneg lam)]
    _ ≤ exp (lam ^ 2 * v) := by linarith [add_one_le_exp (lam ^ 2 * v)]

/-- **Exponential tail for bounded i.i.d. rows.** If `|g - m| ≤ c` with `m = E g`,
`E (g - m)² ≤ v`, `0 < δ` and `δ c ≤ 2 v`, then
`P(Σᵢ (g(xᵢ) - m) ≥ n δ) ≤ exp(-n δ²/(4v))`. -/
theorem chernoff_bounded {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {n : ℕ}
    (g : α → ℝ) (gm : Measurable g) {c v δ : ℝ}
    (cap : ∀ y, |g y - ∫ z, g z ∂(P : Measure α)| ≤ c)
    (var : (∫ y, (g y - ∫ z, g z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) ≤ v)
    (hv : 0 < v) (hδ : 0 < δ) (hδc : δ * c ≤ 2 * v) :
    (sample P n).real {x | (n : ℝ) * δ ≤ ∑ i, (g (x i) - ∫ z, g z ∂(P : Measure α))} ≤
      exp (-(n * δ ^ 2 / (4 * v))) := by
  set μ : Measure α := (P : Measure α)
  set m := ∫ z, g z ∂μ
  set Z : α → ℝ := fun y => g y - m
  have Zm : Measurable Z := gm.sub measurable_const
  set lam := δ / (2 * v) with hlam
  have hlam0 : 0 ≤ lam := by positivity
  have hlc : lam * c ≤ 1 := by
    rw [hlam, div_mul_eq_mul_div, div_le_one (by positivity)]; exact hδc
  have gi : Integrable g μ := by
    refine integrable_of_bound' gm (c + |m|) fun y => ?_
    calc |g y| = |(g y - m) + m| := by ring_nf
      _ ≤ |g y - m| + |m| := abs_add _ _
      _ ≤ c + |m| := by linarith [cap y]
  have mean : (∫ y, Z y ∂μ) = 0 := by
    simp only [Z]; rw [integral_sub gi (integrable_const m)]; simp [m]
  have one := row_exp_moment P Z Zm cap hlc hlam0 mean var
  -- the exponential moment of the sum
  have prodE : (∫ x, exp (lam * ∑ i, Z (x i)) ∂sample P n) ≤ exp (lam ^ 2 * v) ^ n := by
    have e : (fun x : Fin n → α => exp (lam * ∑ i, Z (x i))) =
        fun x => ∏ i, exp (lam * Z (x i)) := by
      funext x; rw [mul_sum, exp_sum]
    rw [e, sample_prod_integral P (fun _ y => exp (lam * Z y))]
    calc (∏ _i : Fin n, ∫ y, exp (lam * Z y) ∂μ) ≤ ∏ _i : Fin n, exp (lam ^ 2 * v) :=
          prod_le_prod (fun _ _ => integral_nonneg fun _ => (exp_pos _).le) fun _ _ => one
      _ = _ := by simp
  -- Markov
  set S : (Fin n → α) → ℝ := fun x => exp (lam * ∑ i, Z (x i))
  have Sm : Measurable S := by
    apply Measurable.exp; apply Measurable.const_mul
    exact Finset.measurable_sum _ fun i _ => Zm.comp (measurable_pi_apply i)
  have Si : Integrable S (sample P n) := by
    refine integrable_of_bound' Sm (exp (lam * (n * c))) fun x => ?_
    rw [abs_of_pos (exp_pos _)]
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_left _ hlam0
    calc ∑ i, Z (x i) ≤ ∑ _i : Fin n, c := sum_le_sum fun i _ => (le_abs_self _).trans (cap _)
      _ = n * c := by simp
  have mk := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => (exp_pos _).le) Si
    (exp (lam * (n * δ)))
  have sub : {x : Fin n → α | (n : ℝ) * δ ≤ ∑ i, (g (x i) - m)} ⊆
      {x | exp (lam * (n * δ)) ≤ S x} := by
    intro x hx
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam0)
  have mono := measureReal_mono sub (μ := sample P n)
  have pos := exp_pos (lam * (n * δ))
  have key : (sample P n).real {x | (n : ℝ) * δ ≤ ∑ i, (g (x i) - m)} ≤
      exp (lam ^ 2 * v) ^ n / exp (lam * (n * δ)) := by
    rw [le_div_iff₀ pos]
    calc _ ≤ (sample P n).real {x | exp (lam * (n * δ)) ≤ S x} * exp (lam * (n * δ)) :=
          mul_le_mul_of_nonneg_right mono pos.le
      _ ≤ ∫ x, S x ∂sample P n := by rw [mul_comm]; exact mk
      _ ≤ _ := prodE
  refine key.trans (le_of_eq ?_)
  rw [← exp_nat_mul, ← exp_sub]
  congr 1
  rw [hlam]; field_simp; ring

/-- Two-sided version of `chernoff_bounded`. -/
theorem chernoff_two_sided {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {n : ℕ}
    (g : α → ℝ) (gm : Measurable g) {c v δ : ℝ}
    (cap : ∀ y, |g y - ∫ z, g z ∂(P : Measure α)| ≤ c)
    (var : (∫ y, (g y - ∫ z, g z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) ≤ v)
    (hv : 0 < v) (hδ : 0 < δ) (hδc : δ * c ≤ 2 * v) :
    (sample P n).real {x | (n : ℝ) * δ ≤ |∑ i, (g (x i) - ∫ z, g z ∂(P : Measure α))|} ≤
      2 * exp (-(n * δ ^ 2 / (4 * v))) := by
  set μ : Measure α := (P : Measure α)
  have up := chernoff_bounded P (n := n) g gm cap var hv hδ hδc
  have gi : Integrable g μ := by
    refine integrable_of_bound' gm (c + |∫ z, g z ∂μ|) fun y => ?_
    calc |g y| = |(g y - ∫ z, g z ∂μ) + ∫ z, g z ∂μ| := by ring_nf
      _ ≤ _ := (abs_add _ _).trans (by linarith [cap y])
  have hneg : ∫ z, (-g z) ∂μ = -∫ z, g z ∂μ := integral_neg g
  have cap' : ∀ y, |(-g) y - ∫ z, (-g) z ∂μ| ≤ c := fun y => by
    simp only [Pi.neg_apply]; rw [hneg, show -g y - -∫ z, g z ∂μ = -(g y - ∫ z, g z ∂μ) by ring,
      abs_neg]; exact cap y
  have var' : (∫ y, ((-g) y - ∫ z, (-g) z ∂μ) ^ 2 ∂μ) ≤ v := by
    simp only [Pi.neg_apply]; rw [hneg]
    have : (fun y => (-g y - -∫ z, g z ∂μ) ^ 2) = fun y => (g y - ∫ z, g z ∂μ) ^ 2 := by
      funext y; ring
    rw [this]; exact var
  have down := chernoff_bounded P (n := n) (-g) gm.neg cap' var' hv hδ hδc
  have sub : {x : Fin n → α | (n : ℝ) * δ ≤ |∑ i, (g (x i) - ∫ z, g z ∂μ)|} ⊆
      {x | (n : ℝ) * δ ≤ ∑ i, (g (x i) - ∫ z, g z ∂μ)} ∪
      {x | (n : ℝ) * δ ≤ ∑ i, ((-g) (x i) - ∫ z, (-g) z ∂μ)} := by
    intro x hx
    simp only [Set.mem_setOf_eq, Set.mem_union, Pi.neg_apply] at hx ⊢
    rw [hneg]
    rcases le_abs'.mp hx with h | h
    · right
      have : ∑ i, (-g (x i) - -∫ z, g z ∂μ) = -∑ i, (g (x i) - ∫ z, g z ∂μ) := by
        rw [← sum_neg_distrib]; congr 1; funext i; ring
      rw [this]; linarith
    · left; exact h
  calc _ ≤ _ := measureReal_mono sub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ _ := by linarith

/-! ## Truncation of the Gram rows -/

section Gram

variable {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {d : ℕ} (B : α → Fin d → ℝ)

/-- Squared Euclidean norm of a row. -/
def sqNorm (y : Fin d → ℝ) : ℝ := ∑ m, y m ^ 2

/-- The truncated row `X = B 1{‖B‖ ≤ H}`. -/
def truncRow (H : ℝ) (y : α) : Fin d → ℝ := if sqNorm (B y) ≤ H ^ 2 then B y else 0

theorem cs_dot (u y : Fin d → ℝ) : (∑ m, u m * y m) ^ 2 ≤ sqNorm u * sqNorm y := by
  unfold sqNorm; exact sum_mul_sq_le_sq_mul_sq univ u y

theorem sqNorm_nonneg (y : Fin d → ℝ) : 0 ≤ sqNorm y := sum_nonneg fun _ _ => sq_nonneg _

theorem sqNorm_sq_le (y : Fin d → ℝ) : sqNorm y ^ 2 ≤ d * ∑ m, y m ^ 4 := by
  unfold sqNorm
  have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun m => y m ^ 2)
  simp only [card_univ, Fintype.card_fin] at this
  calc _ ≤ _ := this
    _ = _ := by congr 1; refine sum_congr rfl fun m _ => by ring

/-- Pointwise: the tail part of `(uᵀB)²` is at most `‖u‖² d Σ_m B_m⁴ / H²`. -/
theorem tail_pointwise (u y : Fin d → ℝ) {H : ℝ} (hH : 0 < H) :
    (if H ^ 2 < sqNorm y then (∑ m, u m * y m) ^ 2 else 0) ≤
      sqNorm u * (d * ∑ m, y m ^ 4) / H ^ 2 := by
  have hH2 : 0 < H ^ 2 := by positivity
  have r0 : 0 ≤ sqNorm u * (d * ∑ m, y m ^ 4) / H ^ 2 := by
    apply div_nonneg _ hH2.le
    exact mul_nonneg (sqNorm_nonneg u) (mul_nonneg (Nat.cast_nonneg _)
      (sum_nonneg fun _ _ => by positivity))
  split_ifs with h
  · have S0 := sqNorm_nonneg y
    have step : sqNorm y ≤ sqNorm y ^ 2 / H ^ 2 := by
      rw [le_div_iff₀ hH2]; nlinarith
    calc (∑ m, u m * y m) ^ 2 ≤ sqNorm u * sqNorm y := cs_dot u y
      _ ≤ sqNorm u * (sqNorm y ^ 2 / H ^ 2) := mul_le_mul_of_nonneg_left step (sqNorm_nonneg u)
      _ ≤ sqNorm u * ((d * ∑ m, y m ^ 4) / H ^ 2) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (sqNorm_sq_le y) hH2.le)
            (sqNorm_nonneg u)
      _ = _ := by ring
  · exact r0

variable {B}

theorem measurable_dot (Bm : ∀ m, Measurable fun y => B y m) (u : Fin d → ℝ) :
    Measurable fun y => ∑ m, u m * B y m :=
  Finset.measurable_sum _ fun m _ => measurable_const.mul (Bm m)

theorem measurable_sqNorm (Bm : ∀ m, Measurable fun y => B y m) :
    Measurable fun y => sqNorm (B y) :=
  Finset.measurable_sum _ fun m _ => (Bm m).pow_const 2

/-- **Truncation tail.** `E[(uᵀB)² 1{‖B‖² > H²}] ≤ ‖u‖² d² M₀ / H²` when `E B_m⁴ ≤ M₀`. -/
theorem gram_truncation_tail (Bm : ∀ m, Measurable fun y => B y m)
    (B4 : ∀ m, Integrable (fun y => B y m ^ 4) (P : Measure α)) {M₀ : ℝ}
    (hM : ∀ m, (∫ y, B y m ^ 4 ∂(P : Measure α)) ≤ M₀) (u : Fin d → ℝ) {H : ℝ} (hH : 0 < H) :
    (∫ y, (if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0) ∂(P : Measure α)) ≤
      sqNorm u * (d ^ 2 * M₀) / H ^ 2 := by
  set μ : Measure α := (P : Measure α)
  have dom_i : Integrable (fun y => sqNorm u * (d * ∑ m, B y m ^ 4) / H ^ 2) μ := by
    have : Integrable (fun y => ∑ m, B y m ^ 4) μ := integrable_finset_sum _ fun m _ => B4 m
    exact ((this.const_mul (d : ℝ)).const_mul (sqNorm u)).div_const _
  have meas : Measurable fun y => if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_sqNorm Bm))
      ((measurable_dot Bm u).pow_const 2) measurable_const
  have nonneg : ∀ y, 0 ≤ (if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0) := by
    intro y; split_ifs <;> positivity
  calc _ ≤ ∫ y, sqNorm u * (d * ∑ m, B y m ^ 4) / H ^ 2 ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ nonneg) dom_i
          (ae_of_all _ fun y => tail_pointwise u (B y) hH)
    _ = sqNorm u * (d * ∑ m, ∫ y, B y m ^ 4 ∂μ) / H ^ 2 := by
        rw [integral_div, integral_const_mul, integral_const_mul, integral_finset_sum _
          fun m _ => B4 m]
    _ ≤ sqNorm u * (d * ∑ _m : Fin d, M₀) / H ^ 2 := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (sqNorm_nonneg u)
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => hM m) (Nat.cast_nonneg _)
    _ = _ := by simp; ring

theorem sq_le_one_add_four (x : ℝ) : |x ^ 2| ≤ 1 + x ^ 4 := by
  rw [abs_of_nonneg (sq_nonneg x)]; nlinarith [sq_nonneg (x ^ 2 - 1)]

theorem dot_sq_integrable (Bm : ∀ m, Measurable fun y => B y m)
    (B4 : ∀ m, Integrable (fun y => B y m ^ 4) (P : Measure α)) (u : Fin d → ℝ) :
    Integrable (fun y => (∑ m, u m * B y m) ^ 2) (P : Measure α) := by
  set μ : Measure α := (P : Measure α)
  have S2 : ∀ m, Integrable (fun y => B y m ^ 2) μ := fun m =>
    ((integrable_const 1).add (B4 m)).mono' ((Bm m).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact sq_le_one_add_four _)
  have Si : Integrable (fun y => sqNorm u * sqNorm (B y)) μ :=
    (integrable_finset_sum _ fun m _ => S2 m).const_mul _
  refine Si.mono' ((measurable_dot Bm u).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact cs_dot u (B y)

/-- The truncated quadratic form is the full one minus the tail. -/
theorem trunc_dot_sq (u : Fin d → ℝ) (H : ℝ) (y : α) :
    (∑ m, u m * truncRow B H y m) ^ 2 = (∑ m, u m * B y m) ^ 2 -
      (if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0) := by
  unfold truncRow
  by_cases h : sqNorm (B y) ≤ H ^ 2
  · rw [if_pos h, if_neg (not_lt.mpr h)]; ring
  · rw [if_neg h, if_pos (not_le.mp h)]; simp

/-- **Truncated rows keep half the Gram constant.** If `E(uᵀB)² ≥ κ₀ ‖u‖²` and
`2 d² M₀ ≤ κ₀ H²`, then `E(uᵀX)² ≥ κ₀ ‖u‖²/2` for `X = B 1{‖B‖ ≤ H}`. -/
theorem gram_truncated_lower (Bm : ∀ m, Measurable fun y => B y m)
    (B4 : ∀ m, Integrable (fun y => B y m ^ 4) (P : Measure α)) {M₀ κ₀ H : ℝ}
    (hM : ∀ m, (∫ y, B y m ^ 4 ∂(P : Measure α)) ≤ M₀) (hH : 0 < H)
    (hHM : 2 * (d ^ 2 * M₀) ≤ κ₀ * H ^ 2) (u : Fin d → ℝ)
    (pop : κ₀ * sqNorm u ≤ ∫ y, (∑ m, u m * B y m) ^ 2 ∂(P : Measure α)) :
    κ₀ * sqNorm u / 2 ≤ ∫ y, (∑ m, u m * truncRow B H y m) ^ 2 ∂(P : Measure α) := by
  set μ : Measure α := (P : Measure α)
  have tail := gram_truncation_tail P Bm B4 hM u hH
  have full := dot_sq_integrable P Bm B4 u
  have meas : Measurable fun y => if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0 :=
    Measurable.ite (measurableSet_lt measurable_const (measurable_sqNorm Bm))
      ((measurable_dot Bm u).pow_const 2) measurable_const
  have ti : Integrable (fun y => if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0) μ :=
    full.mono' meas.aestronglyMeasurable (ae_of_all _ fun y => by
      rw [Real.norm_eq_abs]; split_ifs
      · rw [abs_of_nonneg (sq_nonneg _)]
      · simp; positivity)
  have e : (∫ y, (∑ m, u m * truncRow B H y m) ^ 2 ∂μ) = (∫ y, (∑ m, u m * B y m) ^ 2 ∂μ) -
      ∫ y, (if H ^ 2 < sqNorm (B y) then (∑ m, u m * B y m) ^ 2 else 0) ∂μ := by
    simp_rw [trunc_dot_sq]; exact integral_sub full ti
  rw [e]
  have hH2 : 0 < H ^ 2 := by positivity
  have small : sqNorm u * (d ^ 2 * M₀) / H ^ 2 ≤ κ₀ * sqNorm u / 2 := by
    rw [div_le_iff₀ hH2]
    have := mul_le_mul_of_nonneg_left hHM (sqNorm_nonneg u)
    nlinarith
  linarith

omit [MeasurableSpace α] in
theorem quad_expand (u z : Fin d → ℝ) :
    (∑ m, u m * z m) ^ 2 = ∑ l, ∑ m, u l * u m * (z l * z m) := by
  rw [sq, sum_mul_sum]; refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => by ring

omit [MeasurableSpace α] in
theorem trunc_entry_le (H : ℝ) (y : α) (l m : Fin d) :
    |truncRow B H y l * truncRow B H y m| ≤ H ^ 2 := by
  unfold truncRow
  split_ifs with h
  · have hl : B y l ^ 2 ≤ sqNorm (B y) :=
      single_le_sum (f := fun k => B y k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ l)
    have hm : B y m ^ 2 ≤ sqNorm (B y) :=
      single_le_sum (f := fun k => B y k ^ 2) (fun _ _ => sq_nonneg _) (mem_univ m)
    rw [abs_mul]
    nlinarith [sq_abs (B y l), sq_abs (B y m), sq_nonneg (|B y l| - |B y m|)]
  · simp; positivity

theorem trunc_measurable (Bm : ∀ m, Measurable fun y => B y m) (H : ℝ) (l : Fin d) :
    Measurable fun y => truncRow B H y l := by
  unfold truncRow
  have : (fun y => (if sqNorm (B y) ≤ H ^ 2 then B y else 0) l) =
      fun y => if sqNorm (B y) ≤ H ^ 2 then B y l else 0 := by
    funext y; split_ifs <;> rfl
  rw [this]
  exact Measurable.ite (measurableSet_le (measurable_sqNorm Bm) measurable_const) (Bm l)
    measurable_const

/-- **The moderate-row Gram event (Lemma 8.11.1).** For independent rows `B` with
`E B_m⁴ ≤ M₀`, population Gram form `≥ κ₀ ‖u‖²` and truncation level `H` with
`2 d² M₀ ≤ κ₀ H²`, except on an event of probability at most `2 d² exp(-n κ₀²/(64 d² H⁴))`,
simultaneously for every `u`, `Σᵢ (uᵀBᵢ)² 1{‖Bᵢ‖ ≤ H} ≥ n κ₀ ‖u‖²/4`. -/
theorem moderate_gram_event {n : ℕ} (Bm : ∀ m, Measurable fun y => B y m)
    (B4 : ∀ m, Integrable (fun y => B y m ^ 4) (P : Measure α)) {M₀ κ₀ H : ℝ}
    (hM : ∀ m, (∫ y, B y m ^ 4 ∂(P : Measure α)) ≤ M₀) (hH : 0 < H) (hκ : 0 < κ₀)
    (hHM : 2 * (d ^ 2 * M₀) ≤ κ₀ * H ^ 2) (hd : 0 < d) (hκH : κ₀ ≤ 4 * d * H ^ 2)
    (pop : ∀ u : Fin d → ℝ, κ₀ * sqNorm u ≤ ∫ y, (∑ m, u m * B y m) ^ 2 ∂(P : Measure α)) :
    (sample P n).real {x | ∃ u : Fin d → ℝ,
        ∑ i, (∑ m, u m * truncRow B H (x i) m) ^ 2 < n * κ₀ * sqNorm u / 4} ≤
      2 * d ^ 2 * exp (-(n * κ₀ ^ 2 / (64 * d ^ 2 * H ^ 4))) := by
  set μ : Measure α := (P : Measure α)
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hH2 : 0 < H ^ 2 := by positivity
  set g : Fin d → Fin d → α → ℝ := fun l m y => truncRow B H y l * truncRow B H y m with hg
  have gm : ∀ l m, Measurable (g l m) := fun l m =>
    (trunc_measurable Bm H l).mul (trunc_measurable Bm H m)
  have gb : ∀ l m y, |g l m y| ≤ H ^ 2 := fun l m y => trunc_entry_le H y l m
  have gi : ∀ l m, Integrable (g l m) μ := fun l m => integrable_of_bound' (gm l m) _ (gb l m)
  set E : Fin d → Fin d → ℝ := fun l m => ∫ y, g l m y ∂μ
  have Eb : ∀ l m, |E l m| ≤ H ^ 2 := fun l m => by
    calc |E l m| ≤ ∫ y, |g l m y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, H ^ 2 ∂μ := integral_mono (gi l m).abs (integrable_const _) (gb l m)
      _ = H ^ 2 := by simp
  set δ' := κ₀ / (4 * d) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  -- one entry
  have entry : ∀ l m, (sample P n).real {x | (n : ℝ) * δ' ≤ |∑ i, (g l m (x i) - E l m)|} ≤
      2 * exp (-(n * κ₀ ^ 2 / (64 * d ^ 2 * H ^ 4))) := by
    intro l m
    have cap : ∀ y, |g l m y - E l m| ≤ 2 * H ^ 2 := fun y =>
      (abs_sub _ _).trans (by linarith [gb l m y, Eb l m])
    have var : (∫ y, (g l m y - E l m) ^ 2 ∂μ) ≤ H ^ 4 := by
      refine (bounded_variance P (g l m) (gm l m) (gb l m)).trans ?_
      have pw : ∀ y, g l m y ^ 2 ≤ H ^ 4 := fun y => by
        calc g l m y ^ 2 = |g l m y| ^ 2 := (sq_abs _).symm
          _ ≤ (H ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (gb l m y) 2
          _ = H ^ 4 := by ring
      have g2i : Integrable (fun y => g l m y ^ 2) μ :=
        integrable_of_bound' ((gm l m).pow_const 2) (H ^ 4) fun y => by
          rw [abs_of_nonneg (sq_nonneg _)]; exact pw y
      calc (∫ y, g l m y ^ 2 ∂μ) ≤ ∫ _y, H ^ 4 ∂μ := integral_mono g2i (integrable_const _) pw
        _ = H ^ 4 := by simp
    have hδc : δ' * (2 * H ^ 2) ≤ 2 * H ^ 4 := by
      rw [hδ', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have := chernoff_two_sided P (n := n) (g l m) (gm l m) cap var (by positivity) hδ'0 hδc
    have ex : (n : ℝ) * δ' ^ 2 / (4 * H ^ 4) = n * κ₀ ^ 2 / (64 * d ^ 2 * H ^ 4) := by
      rw [hδ']; ring
    rw [ex] at this; exact this
  -- the good event forces the quadratic lower bound
  set D : (Fin n → α) → Fin d → Fin d → ℝ := fun x l m => ∑ i, (g l m (x i) - E l m)
  have incl : {x : Fin n → α | ∃ u : Fin d → ℝ,
      ∑ i, (∑ m, u m * truncRow B H (x i) m) ^ 2 < n * κ₀ * sqNorm u / 4} ⊆
      ⋃ lm ∈ (univ : Finset (Fin d × Fin d)),
        {x | (n : ℝ) * δ' ≤ |∑ i, (g lm.1 lm.2 (x i) - E lm.1 lm.2)|} := by
    intro x ⟨u, hu⟩
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, mem_univ, exists_true_left, not_exists,
      not_le, Prod.forall] at hnot
    have expand : ∑ i, (∑ m, u m * truncRow B H (x i) m) ^ 2 =
        ∑ l, ∑ m, u l * u m * ∑ i, g l m (x i) := by
      simp_rw [quad_expand, mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
      rw [sum_comm]
    have split : ∀ l m, ∑ i, g l m (x i) = n * E l m + D x l m := fun l m => by
      simp only [D, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have popT : κ₀ * sqNorm u / 2 ≤ ∑ l, ∑ m, u l * u m * E l m := by
      have h := gram_truncated_lower P Bm B4 hM hH hHM u (pop u)
      have e : (∫ y, (∑ m, u m * truncRow B H y m) ^ 2 ∂μ) = ∑ l, ∑ m, u l * u m * E l m := by
        simp_rw [quad_expand]
        rw [integral_finset_sum _ fun l _ => integrable_finset_sum _ fun m _ =>
          (gi l m).const_mul _]
        refine sum_congr rfl fun l _ => ?_
        rw [integral_finset_sum _ fun m _ => (gi l m).const_mul _]
        refine sum_congr rfl fun m _ => ?_
        rw [integral_const_mul]
      rw [← e]; exact h
    have l1 : (∑ l, |u l|) ^ 2 ≤ d * sqNorm u := by
      have := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun l => |u l|)
      simp only [card_univ, Fintype.card_fin, sq_abs] at this
      exact this
    have dev : |∑ l, ∑ m, u l * u m * D x l m| ≤ n * δ' * (d * sqNorm u) := by
      calc |∑ l, ∑ m, u l * u m * D x l m| ≤ ∑ l, ∑ m, |u l| * |u m| * (n * δ') := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_)
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m _ => ?_)
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hnot l m).le (by positivity)
        _ = n * δ' * (∑ l, |u l|) ^ 2 := by
            rw [sq, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun l _ => ?_
            rw [mul_sum]; refine sum_congr rfl fun m _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left l1 (by positivity)
    have total : ∑ i, (∑ m, u m * truncRow B H (x i) m) ^ 2 =
        n * (∑ l, ∑ m, u l * u m * E l m) + ∑ l, ∑ m, u l * u m * D x l m := by
      rw [expand, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun m _ => ?_
      rw [split]; ring
    have hδd : δ' * d = κ₀ / 4 := by rw [hδ']; field_simp; ring
    have lo := (abs_le.mp dev).1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have k1 := mul_le_mul_of_nonneg_left popT hn0
    rw [total] at hu
    have : (n : ℝ) * δ' * (d * sqNorm u) = n * κ₀ * sqNorm u / 4 := by
      calc (n : ℝ) * δ' * (d * sqNorm u) = n * (δ' * d) * sqNorm u := by ring
        _ = _ := by rw [hδd]; ring
    nlinarith
  calc _ ≤ _ := measureReal_mono incl
    _ ≤ ∑ lm ∈ (univ : Finset (Fin d × Fin d)), (sample P n).real
          {x | (n : ℝ) * δ' ≤ |∑ i, (g lm.1 lm.2 (x i) - E lm.1 lm.2)|} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _lm ∈ (univ : Finset (Fin d × Fin d)), 2 * exp (-(n * κ₀ ^ 2 / (64 * d ^ 2 * H ^ 4))) :=
        sum_le_sum fun lm _ => entry lm.1 lm.2
    _ = _ := by simp; ring

omit [MeasurableSpace α] in
/-- On the retained rows `S = {i : ‖Bᵢ‖ ≤ H}` the truncated quadratic form is the raw one. -/
theorem retained_quadratic {n : ℕ} (H : ℝ) (x : Fin n → α) (w : Fin d → ℝ) :
    ∑ i ∈ univ.filter (fun i => sqNorm (B (x i)) ≤ H ^ 2), (∑ m, w m * B (x i) m) ^ 2 =
      ∑ i, (∑ m, w m * truncRow B H (x i) m) ^ 2 := by
  rw [sum_filter]; refine sum_congr rfl fun i _ => ?_
  unfold truncRow; split_ifs <;> simp

/-- **Lemma 8.11.1, low band, on the Gram event.** Suppose the fitted rows are linear images of
the moderate rows, `yᵀ F(z) = wᵀ B(z)` with `c ‖y‖² ≤ ‖w‖²` (the outer and inner fitted linear
forms of the paper, with `c = C⁻²` on the coarse scale event), and that retained rows have
`‖F‖² ≤ n R²`. Off the bad event of `moderate_gram_event`, the conditional multiplier transform
of the projected design `A = F/√n` satisfies, for `R ‖θ‖ B ≤ L` and `R ‖y‖ 2B ≤ π`,
`‖φ(y)‖² ≤ exp(-(4/π²) e^{-4L} (c κ₀/4) ‖y‖²)`. -/
theorem gram_low_band (ν : ProbabilityMeasure ℝ) {B₀ L R c κ₀ H : ℝ}
    (weights : weightClass ν B₀) (bn : 0 ≤ B₀) (rn : 0 ≤ R) {n k : ℕ} [NeZero n]
    (F : α → Vec k) (x : Fin n → α)
    (good : x ∉ {x : Fin n → α | ∃ u : Fin d → ℝ,
        ∑ i, (∑ m, u m * truncRow B H (x i) m) ^ 2 < n * κ₀ * sqNorm u / 4})
    (coupling : ∀ y : Vec k, ∃ w : Fin d → ℝ,
        (∀ z, ∑ j, F z j * y j = ∑ m, w m * B z m) ∧ c * energy y ≤ sqNorm w)
    (hκ : 0 ≤ κ₀)
    (small : ∀ z, sqNorm (B z) ≤ H ^ 2 → energy (F z) ≤ n * R ^ 2) (θ y : Vec k)
    (tiltBand : R * √(energy θ) * B₀ ≤ L) (freqBand : R * √(energy y) * (2 * B₀) ≤ π) :
    ‖fittedTransform ν (project (fun i => (√(n : ℝ))⁻¹ • F (x i)) θ)
        (project (fun i => (√(n : ℝ))⁻¹ • F (x i)) y)‖ ^ 2 ≤
      exp (-((4 / π ^ 2) * exp (-4 * L)) * (c * κ₀ / 4) * energy y) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.mpr hn
  set A : Rows n k := fun i => (√(n : ℝ))⁻¹ • F (x i)
  set S := univ.filter (fun i : Fin n => sqNorm (B (x i)) ≤ H ^ 2)
  apply fitted_fourier_low_band ν weights bn rn A S θ y
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    have := small (x i) hi'
    unfold energy at this ⊢
    simp only [A, Pi.smul_apply, smul_eq_mul, mul_pow, inv_pow, hsq, ← mul_sum]
    rw [inv_mul_le_iff₀ hn]; exact this
  · intro v
    obtain ⟨w, hw, hcw⟩ := coupling v
    have gq : (n : ℝ) * κ₀ * sqNorm w / 4 ≤ ∑ i, (∑ m, w m * truncRow B H (x i) m) ^ 2 := by
      by_contra h; exact good ⟨w, lt_of_not_le h⟩
    have proj : ∀ i, project A v i = (√(n : ℝ))⁻¹ * ∑ m, w m * B (x i) m := fun i => by
      simp only [project, A, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]; rw [hw]
    simp_rw [proj, mul_pow, inv_pow, hsq, ← mul_sum]
    rw [retained_quadratic, le_inv_mul_iff₀ hn]
    calc (n : ℝ) * (c * κ₀ / 4 * energy v) = c * energy v * (n * κ₀ / 4) := by ring
      _ ≤ sqNorm w * (n * κ₀ / 4) := mul_le_mul_of_nonneg_right hcw (by positivity)
      _ = _ := by ring
      _ ≤ _ := gq
  · exact tiltBand
  · exact freqBand

end Gram

end Section811
end OrdinaryWildThreeHalves
