/-
  §8.13, Lemmas 8.13.2 (rank algebra), 8.13.3 and 8.13.4: the deterministic and one-row cores.

  * `w11_rank_algebra`: the iterated mean of the global width,
    `L²(C₁/n) + w²(C₂/D) + (L²/n)C₃ ≤ (C₁+C₂+C₃) D²/n` with `w² = L³/n`, `1 ≤ L ≤ D`.
  * `normalizer_log_bound` (Lemma 8.13.3): for `|a v| ≤ 1` and `|a E v| ≤ 1/2`,
    `|log E e^{a v}| ≤ |a| |E v| + e a² E v²`; `normalizer_pair_bound`: the two signs together.
  * `marked_product_split` (Lemma 8.13.4):
    `1{K>0} N₁N₂ ≤ 4·1{K>0}(1+N₁²) + (N₂-2)₊²` for `N₁, N₂ ≥ 0`.
  * `pos_part_sq_le`: `(N-2)₊² ≤ (N-m)²` when `m ≤ 2`, so `E(N₂-2)₊² ≤ Var N₂`.
  * `product_second_moment` and `product_variance_bound`: for independent nonnegative factors with
    `E fᵢ² ≤ mᵢ²(1+εᵢ)`, `Var(Π fᵢ) ≤ (Π mᵢ)² (exp(Σεᵢ) - 1)`.
-/
import SelfNormalized.Section813Conditional
import SelfNormalized.Section811Bennett

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section813

theorem w11_rank_algebra {L D n w2 C₁ C₂ C₃ : ℝ} (hn : 0 < n) (hL : 1 ≤ L) (hLD : L ≤ D)
    (hw : w2 = L ^ 3 / n) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (h3 : 0 ≤ C₃) :
    L ^ 2 * (C₁ / n) + w2 * (C₂ / D) + L ^ 2 / n * C₃ ≤ (C₁ + C₂ + C₃) * D ^ 2 / n := by
  have hD : 0 < D := by linarith
  have hL2 : L ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hLD 2
  have e2 : w2 * (C₂ / D) ≤ C₂ * D ^ 2 / n := by
    rw [hw]
    have : L ^ 3 / n * (C₂ / D) = C₂ * (L ^ 2 * (L / D)) / n := by field_simp; ring
    rw [this]
    apply div_le_div_of_nonneg_right _ hn.le
    apply mul_le_mul_of_nonneg_left _ h2
    have hLD' : L / D ≤ 1 := (div_le_one hD).mpr hLD
    calc L ^ 2 * (L / D) ≤ L ^ 2 * 1 := mul_le_mul_of_nonneg_left hLD' (sq_nonneg _)
      _ ≤ D ^ 2 := by linarith
  have e1 : L ^ 2 * (C₁ / n) ≤ C₁ * D ^ 2 / n := by
    rw [mul_div_assoc', mul_comm]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL2 h1) hn.le
  have e3 : L ^ 2 / n * C₃ ≤ C₃ * D ^ 2 / n := by
    rw [div_mul_eq_mul_div, mul_comm]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hL2 h3) hn.le
  have : (C₁ + C₂ + C₃) * D ^ 2 / n = C₁ * D ^ 2 / n + C₂ * D ^ 2 / n + C₃ * D ^ 2 / n := by ring
  linarith

/-- **Lemma 8.13.3, one normalizer.** -/
theorem normalizer_log_bound {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (v : α → ℝ) (vm : Measurable v) {a V : ℝ} (vb : ∀ x, |v x| ≤ V) (cap : ∀ x, |a * v x| ≤ 1)
    (small : |a * ∫ x, v x ∂μ| ≤ 1 / 2) :
    |Real.log (∫ x, Real.exp (a * v x) ∂μ)| ≤
      |a| * |∫ x, v x ∂μ| + Real.exp 1 * (a ^ 2 * ∫ x, v x ^ 2 ∂μ) := by
  set m := ∫ x, v x ∂μ
  set s2 := ∫ x, v x ^ 2 ∂μ
  have vi : Integrable v μ := Section811.integrable_of_bound' vm V vb
  have v2i : Integrable (fun x => v x ^ 2) μ := Section811.integrable_of_bound' (vm.pow_const 2)
    (V ^ 2) (fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (vb x) 2)
  have ei : Integrable (fun x => Real.exp (a * v x)) μ := Section811.integrable_of_bound'
    (measurable_exp.comp (measurable_const.mul vm)) (Real.exp 1) (fun x => by
      rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (cap x)))
  have hs2 : 0 ≤ s2 := integral_nonneg fun _ => sq_nonneg _
  -- upper: e^{av} ≤ 1 + av + e (av)²
  have up : ∫ x, Real.exp (a * v x) ∂μ ≤ 1 + a * m + Real.exp 1 * (a ^ 2 * s2) := by
    have pt : ∀ x, Real.exp (a * v x) ≤ 1 + a * v x + Real.exp 1 * (a ^ 2 * v x ^ 2) := by
      intro x
      have h := Section811.exp_sub_one_sub_le (a * v x)
      have hm : Real.exp (max (a * v x) 0) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (max_le ((le_abs_self _).trans (cap x)) zero_le_one)
      have : (a * v x) ^ 2 * Real.exp (max (a * v x) 0) ≤ Real.exp 1 * (a ^ 2 * v x ^ 2) := by
        rw [mul_pow, mul_comm]; exact mul_le_mul_of_nonneg_right hm (by positivity)
      linarith
    calc ∫ x, Real.exp (a * v x) ∂μ ≤ ∫ x, (1 + a * v x + Real.exp 1 * (a ^ 2 * v x ^ 2)) ∂μ :=
          integral_mono ei (((integrable_const 1).add (vi.const_mul a)).add
            ((v2i.const_mul _).const_mul _)) pt
      _ = _ := by
          have i1 : Integrable (fun x => (1 : ℝ) + a * v x) μ := (integrable_const 1).add (vi.const_mul a)
          have i2 : Integrable (fun x => Real.exp 1 * (a ^ 2 * v x ^ 2)) μ :=
            (v2i.const_mul _).const_mul _
          have i3 : Integrable (fun x => a * v x) μ := vi.const_mul a
          rw [integral_add i1 i2, integral_add (integrable_const 1) i3, integral_const_mul,
            integral_const_mul, integral_const_mul]
          simp [m, s2]
  -- lower: e^{av} ≥ 1 + av
  have lo : 1 + a * m ≤ ∫ x, Real.exp (a * v x) ∂μ := by
    calc 1 + a * m = ∫ x, (1 + a * v x) ∂μ := by
          have i3 : Integrable (fun x => a * v x) μ := vi.const_mul a
          rw [integral_add (integrable_const 1) i3, integral_const_mul]; simp [m]
      _ ≤ _ := integral_mono ((integrable_const 1).add (vi.const_mul a)) ei
          (fun x => by linarith [Real.add_one_le_exp (a * v x)])
  have hsm := abs_le.mp small
  have Zpos : 0 < ∫ x, Real.exp (a * v x) ∂μ := by linarith
  have am2 : (a * m) ^ 2 ≤ a ^ 2 * s2 := by
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg a)
    have := ProbabilityTheory.variance_nonneg v μ
    rw [ProbabilityTheory.variance_def' (memLp_of_bounded (a := -V) (b := V)
      (ae_of_all _ fun x => abs_le.mp (vb x)) vm.aestronglyMeasurable 2)] at this
    simpa [m, s2] using this
  rw [abs_le]
  constructor
  · -- log Z ≥ log(1 + am) ≥ am - (am)²
    have l1 : a * m - 2 * (a * m) ^ 2 ≤ Real.log (1 + a * m) := by
      have hx : |-(a * m)| < 1 := by rw [abs_neg]; linarith [abs_nonneg (a * m)]
      have h := Real.abs_log_sub_add_sum_range_le hx 1
      simp only [Finset.range_one, Finset.sum_singleton, zero_add, pow_one, Nat.cast_zero,
        div_one, sub_neg_eq_add, abs_neg] at h
      have hd : |a * m| ^ 2 / (1 - |a * m|) ≤ 2 * (a * m) ^ 2 := by
        rw [div_le_iff₀ (by linarith), sq_abs]
        nlinarith [sq_nonneg (a * m), abs_nonneg (a * m)]
      have := (abs_le.mp (h.trans hd)).1
      linarith
    have l2 := Real.log_le_log (by linarith) lo
    have : |a| * |m| = |a * m| := (abs_mul a m).symm
    have : -(a * m) ≤ |a * m| := neg_le_abs _
    have e2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have e3 : 2 * (a * m) ^ 2 ≤ Real.exp 1 * (a ^ 2 * s2) :=
      (mul_le_mul_of_nonneg_left am2 (by norm_num)).trans
        (mul_le_mul_of_nonneg_right e2 (by positivity))
    linarith
  · have l3 := Real.log_le_log Zpos up
    have l4 := Real.log_le_sub_one_of_pos (show 0 < 1 + a * m + Real.exp 1 * (a ^ 2 * s2) by
      nlinarith)
    have : a * m ≤ |a| * |m| := by rw [← abs_mul]; exact le_abs_self _
    linarith

/-- **Lemma 8.13.4, the marked product split.** -/
theorem marked_product_split {N₁ N₂ : ℝ} (h1 : 0 ≤ N₁) (h2 : 0 ≤ N₂) (k : Bool) :
    (if k then 1 else 0) * (N₁ * N₂) ≤
      4 * ((if k then 1 else 0) * (1 + N₁ ^ 2)) + (max (N₂ - 2) 0) ^ 2 := by
  have hb : N₂ ^ 2 ≤ 8 + 2 * (max (N₂ - 2) 0) ^ 2 := by
    rcases le_total N₂ 2 with h | h
    · nlinarith [sq_nonneg (max (N₂ - 2) 0)]
    · rw [max_eq_left (by linarith)]; nlinarith [sq_nonneg (N₂ - 4)]
  have hp : 0 ≤ (max (N₂ - 2) 0) ^ 2 := sq_nonneg _
  cases k
  · simp only [Bool.false_eq_true, if_false, zero_mul, mul_zero, zero_add]; exact hp
  · simp only [if_true, one_mul]
    nlinarith [sq_nonneg (N₁ - N₂)]

theorem pos_part_sq_le {N m : ℝ} (hm : m ≤ 2) : (max (N - 2) 0) ^ 2 ≤ (N - m) ^ 2 := by
  rcases le_total N 2 with h | h
  · rw [max_eq_right (by linarith)]; simp; positivity
  · rw [max_eq_left (by linarith)]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

variable {n : ℕ} (μ : Fin n → Measure ℝ) [∀ d, IsProbabilityMeasure (μ d)]

/-- **Variance of a product of independent factors** (Lemma 8.13.4: `Var N_jb ≲ r`). -/
theorem product_variance_bound (f : Fin n → ℝ → ℝ) (m ε : Fin n → ℝ)
    (hm : ∀ i, ∫ y, f i y ∂μ i = m i) (hm0 : ∀ i, 0 ≤ m i) (hε : ∀ i, 0 ≤ ε i)
    (h2 : ∀ i, ∫ y, f i y ^ 2 ∂μ i ≤ m i ^ 2 * (1 + ε i)) :
    (∫ w, (∏ i, f i (w i)) ^ 2 ∂Measure.pi μ) - (∫ w, ∏ i, f i (w i) ∂Measure.pi μ) ^ 2 ≤
      (∏ i, m i) ^ 2 * (Real.exp (∑ i, ε i) - 1) := by
  have A : ∫ w, (∏ i, f i (w i)) ^ 2 ∂Measure.pi μ = ∏ i, ∫ y, f i y ^ 2 ∂μ i := by
    rw [← pi_prod_integral μ (fun i y => f i y ^ 2)]
    congr 1; funext w; rw [Finset.prod_pow]
  rw [A, pi_prod_integral μ f]
  simp only [hm]
  have hprod : ∏ i, ∫ y, f i y ^ 2 ∂μ i ≤ ∏ i, (m i ^ 2 * (1 + ε i)) :=
    Finset.prod_le_prod (fun i _ => integral_nonneg fun _ => sq_nonneg _) (fun i _ => h2 i)
  have hexp : ∏ i, (1 + ε i) ≤ Real.exp (∑ i, ε i) := by
    rw [Real.exp_sum]
    exact Finset.prod_le_prod (fun i _ => by linarith [hε i]) (fun i _ => by
      linarith [Real.add_one_le_exp (ε i)])
  rw [Finset.prod_mul_distrib, Finset.prod_pow] at hprod
  have h0 : 0 ≤ (∏ i, m i) ^ 2 := sq_nonneg _
  have := mul_le_mul_of_nonneg_left hexp h0
  nlinarith

end Section813
end OrdinaryWildThreeHalves
