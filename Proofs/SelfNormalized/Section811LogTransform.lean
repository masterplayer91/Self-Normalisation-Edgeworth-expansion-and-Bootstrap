/-
  §8.11.1, proof of Lemma 8.11.2: from log transforms to the centered error budget.

  For conditionally independent centered rows `uᵢ` (complex, `|uᵢ| ≤ bᵢ ≤ 1/4`):
  `E exp(Σ uᵢ) = exp(Σᵢ (E uᵢ²/2 + E uᵢ³/6) + err)` with `|err| ≤ Σ bᵢ⁴`.
  This is the paper's "Taylor expansion of `E e^{uᵢ}` costs `C bᵢ⁴` beyond its cubic term, and
  changing to the logarithm costs a further `C bᵢ⁴`", with `C = 1`.
-/
import SelfNormalized.Section811HighBand

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- Pointwise: `‖eᵘ - (1 + u + u²/2 + u³/6)‖ ≤ (5/96)‖u‖⁴` for `‖u‖ ≤ 1`. -/
theorem cexp_taylor4 {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖Complex.exp u - (1 + u + u ^ 2 / 2 + u ^ 3 / 6)‖ ≤ 5 / 96 * ‖u‖ ^ 4 := by
  have h := Complex.exp_bound hu (n := 4) (by norm_num)
  simp only [sum_range_succ, sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  norm_num at h
  convert h using 1
  ring

/-- **One row.** For a centered complex row `‖U‖ ≤ b ≤ 1/4`,
`E e^U = exp(L)` with `‖L - (E U²/2 + E U³/6)‖ ≤ b⁴`. -/
theorem row_log_expansion {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (U : Ω → ℂ) (Um : Measurable U) {b : ℝ} (b0 : 0 ≤ b) (hb : b ≤ 1 / 4) (cap : ∀ ω, ‖U ω‖ ≤ b)
    (mean : ∫ ω, U ω ∂μ = 0) :
    ∃ L : ℂ, (∫ ω, Complex.exp (U ω) ∂μ) = Complex.exp L ∧
      ‖L - ((∫ ω, U ω ^ 2 ∂μ) / 2 + (∫ ω, U ω ^ 3 ∂μ) / 6)‖ ≤ b ^ 4 := by
  have intb : ∀ {f : Ω → ℂ} (C : ℝ), Measurable f → (∀ ω, ‖f ω‖ ≤ C) → Integrable f μ :=
    fun C fm hf => (integrable_const C).mono' fm.aestronglyMeasurable (ae_of_all _ hf)
  have Ui : Integrable U μ := intb b Um cap
  have U2i : Integrable (fun ω => U ω ^ 2) μ := intb (b ^ 2) (Um.pow_const 2) fun ω => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (cap ω) 2
  have U3i : Integrable (fun ω => U ω ^ 3) μ := intb (b ^ 3) (Um.pow_const 3) fun ω => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (cap ω) 3
  have Ei : Integrable (fun ω => Complex.exp (U ω)) μ :=
    intb (Real.exp b) (Complex.measurable_exp.comp Um) fun ω => by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (cap ω))
  have Pi : Integrable (fun ω => 1 + U ω + U ω ^ 2 / 2 + U ω ^ 3 / 6) μ :=
    (((integrable_const 1).add Ui).add (U2i.div_const 2)).add (U3i.div_const 6)
  set T : ℂ := (∫ ω, U ω ^ 2 ∂μ) / 2 + (∫ ω, U ω ^ 3 ∂μ) / 6
  set m : ℂ := ∫ ω, Complex.exp (U ω) ∂μ
  have hP : (∫ ω, (1 + U ω + U ω ^ 2 / 2 + U ω ^ 3 / 6) ∂μ) = 1 + T := by
    have i1 : Integrable (fun ω => 1 + U ω) μ := (integrable_const 1).add Ui
    have i2 : Integrable (fun ω => 1 + U ω + U ω ^ 2 / 2) μ := i1.add (U2i.div_const 2)
    have i3 : Integrable (fun ω => U ω ^ 3 / 6) μ := U3i.div_const 6
    have i4 : Integrable (fun ω => U ω ^ 2 / 2) μ := U2i.div_const 2
    rw [integral_add i2 i3, integral_add i1 i4, integral_add (integrable_const 1) Ui, mean,
      integral_div, integral_div]
    simp [T]; ring
  set r : ℂ := m - (1 + T)
  have hr : ‖r‖ ≤ 5 / 96 * b ^ 4 := by
    have e : r = ∫ ω, (Complex.exp (U ω) - (1 + U ω + U ω ^ 2 / 2 + U ω ^ 3 / 6)) ∂μ := by
      rw [integral_sub Ei Pi, hP]
    rw [e]
    have := norm_integral_le_of_norm_le_const (μ := μ) (C := 5 / 96 * b ^ 4)
      (f := fun ω => Complex.exp (U ω) - (1 + U ω + U ω ^ 2 / 2 + U ω ^ 3 / 6))
      (ae_of_all _ fun ω => by
        have hu1 : ‖U ω‖ ≤ 1 := (cap ω).trans (by linarith)
        refine (cexp_taylor4 hu1).trans ?_
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cap ω) 4) (by norm_num))
    simpa using this
  have hT : ‖T‖ ≤ b ^ 2 / 2 + b ^ 3 / 6 := by
    have h2 : ‖∫ ω, U ω ^ 2 ∂μ‖ ≤ b ^ 2 := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (C := b ^ 2) (f := fun ω => U ω ^ 2)
        (ae_of_all _ fun ω => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (cap ω) 2)
      simpa using this
    have h3 : ‖∫ ω, U ω ^ 3 ∂μ‖ ≤ b ^ 3 := by
      have := norm_integral_le_of_norm_le_const (μ := μ) (C := b ^ 3) (f := fun ω => U ω ^ 3)
        (ae_of_all _ fun ω => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (cap ω) 3)
      simpa using this
    calc ‖T‖ ≤ ‖(∫ ω, U ω ^ 2 ∂μ) / 2‖ + ‖(∫ ω, U ω ^ 3 ∂μ) / 6‖ := norm_add_le _ _
      _ = ‖∫ ω, U ω ^ 2 ∂μ‖ / 2 + ‖∫ ω, U ω ^ 3 ∂μ‖ / 6 := by
          rw [norm_div, norm_div]; norm_num
      _ ≤ _ := by linarith
  set w : ℂ := m - 1
  have hw : w = T + r := by simp only [w, r]; ring
  have hwb : ‖w‖ ≤ b ^ 2 := by
    rw [hw]
    have b2 : b ^ 3 ≤ b ^ 2 / 4 := by nlinarith [sq_nonneg b]
    have b4 : b ^ 4 ≤ b ^ 2 / 16 := by nlinarith [sq_nonneg b, mul_nonneg b0 b0]
    calc ‖T + r‖ ≤ ‖T‖ + ‖r‖ := norm_add_le _ _
      _ ≤ b ^ 2 / 2 + b ^ 3 / 6 + 5 / 96 * b ^ 4 := by linarith
      _ ≤ b ^ 2 := by nlinarith
  have hw16 : ‖w‖ ≤ 1 / 16 := hwb.trans (by nlinarith)
  have hw1 : ‖w‖ < 1 := by linarith
  have hm : m = 1 + w := by simp only [w]; ring
  have hm0 : m ≠ 0 := by
    intro h0; rw [hm] at h0
    have : w = -1 := by linear_combination h0
    rw [this, norm_neg, norm_one] at hw1; exact lt_irrefl _ hw1
  refine ⟨Complex.log m, (Complex.exp_log hm0).symm, ?_⟩
  have hlog := Complex.norm_log_one_add_sub_self_le hw1
  rw [← hm] at hlog
  have e : Complex.log m - T = (Complex.log m - w) + r := by rw [hw]; ring
  rw [e]
  have k1 : ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ 8 / 15 * b ^ 4 := by
    have hinv : (1 - ‖w‖)⁻¹ ≤ 16 / 15 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hsq : ‖w‖ ^ 2 ≤ b ^ 4 := by
      calc ‖w‖ ^ 2 ≤ (b ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwb 2
        _ = b ^ 4 := by ring
    have hi0 : 0 ≤ (1 - ‖w‖)⁻¹ := inv_nonneg.mpr (by linarith)
    calc ‖w‖ ^ 2 * (1 - ‖w‖)⁻¹ / 2 ≤ b ^ 4 * (16 / 15) / 2 := by
          gcongr
      _ = 8 / 15 * b ^ 4 := by ring
  calc ‖Complex.log m - w + r‖ ≤ ‖Complex.log m - w‖ + ‖r‖ := norm_add_le _ _
    _ ≤ 8 / 15 * b ^ 4 + 5 / 96 * b ^ 4 := by linarith
    _ ≤ b ^ 4 := by nlinarith [pow_nonneg b0 4]

/-- **The log-transform expansion for conditionally independent rows.** For centered complex rows
`Uᵢ` with `‖Uᵢ‖ ≤ bᵢ ≤ 1/4` under independent (not identically distributed) laws `μᵢ`,
`E exp(Σ Uᵢ) = exp(Σᵢ (E Uᵢ²/2 + E Uᵢ³/6) + err)` with `‖err‖ ≤ Σ bᵢ⁴`. In Lemma 8.11.2,
`Uᵢ = ⟨s, A_{iJ}⟩/√n` and `Σ bᵢ⁴ ≤ Cᵏ (1 + ‖y‖)⁴ L² Γ_J/n`. -/
theorem log_transform_expansion {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Fin n → Measure Ω)
    [∀ i, IsProbabilityMeasure (μ i)] (U : Fin n → Ω → ℂ) (Um : ∀ i, Measurable (U i))
    (b : Fin n → ℝ) (b0 : ∀ i, 0 ≤ b i) (hb : ∀ i, b i ≤ 1 / 4) (cap : ∀ i ω, ‖U i ω‖ ≤ b i)
    (mean : ∀ i, ∫ ω, U i ω ∂(μ i) = 0) :
    ∃ err : ℂ, (∫ x, Complex.exp (∑ i, U i (x i)) ∂(Measure.pi μ)) =
        Complex.exp (∑ i, ((∫ ω, U i ω ^ 2 ∂(μ i)) / 2 + (∫ ω, U i ω ^ 3 ∂(μ i)) / 6) + err) ∧
      ‖err‖ ≤ ∑ i, b i ^ 4 := by
  choose L hL hLb using fun i => row_log_expansion (μ i) (U i) (Um i) (b0 i) (hb i) (cap i) (mean i)
  set T : Fin n → ℂ := fun i => (∫ ω, U i ω ^ 2 ∂(μ i)) / 2 + (∫ ω, U i ω ^ 3 ∂(μ i)) / 6
  refine ⟨∑ i, L i - ∑ i, T i, ?_, ?_⟩
  · have e : (fun x : Fin n → Ω => Complex.exp (∑ i, U i (x i))) =
        fun x => ∏ i, Complex.exp (U i (x i)) := by
      funext x; rw [Complex.exp_sum]
    rw [e]
    let ms : ∀ _ : Fin n, MeasureSpace Ω := fun i => ⟨μ i⟩
    have prod := @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => Ω)
      (fun i ω => Complex.exp (U i ω)) ms
      (fun i => inferInstanceAs (SigmaFinite (μ i)))
    rw [show Measure.pi μ = @volume (Fin n → Ω) (@MeasureSpace.pi (Fin n) _ (fun _ => Ω) ms) from rfl,
      prod]
    have : ∏ i, (∫ ω, Complex.exp (U i ω) ∂(μ i)) = ∏ i, Complex.exp (L i) :=
      prod_congr rfl fun i _ => hL i
    rw [show (∏ i, ∫ x, Complex.exp (U i x) ∂(@volume Ω (ms i))) =
      ∏ i, (∫ ω, Complex.exp (U i ω) ∂(μ i)) from rfl, this, ← Complex.exp_sum]
    congr 1; ring
  · calc ‖∑ i, L i - ∑ i, T i‖ = ‖∑ i, (L i - T i)‖ := by rw [sum_sub_distrib]
      _ ≤ ∑ i, ‖L i - T i‖ := norm_sum_le _ _
      _ ≤ ∑ i, b i ^ 4 := sum_le_sum fun i _ => hLb i

end Section811
end OrdinaryWildThreeHalves
