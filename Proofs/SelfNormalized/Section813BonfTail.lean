/-
  Bonferroni tails by the exceedance-count generating function.
  * `choose_mul_pow_le`: `C(N,m) z^m ≤ (1+z)^N`;
  * `pow_count_eq_prod`: `(1+z)^{#{j ∈ S : s ≤ Vⱼ}} = ∏_{j∈S} (1+z)^{1{s ≤ Vⱼ}}` (measurable form);
  * `tail_amgm`: for any `c > 0`,
    `Σ_{J ⊆ S, |J| = m} ∫ |W| 1{∀ j ∈ J, s ≤ Vⱼ} ≤ (c ∫ W² + c⁻¹ ∫ (1+z)^{2N}) / (2 zᵐ)`.
  With `gauss_count_mgf` the last integral is `≤ exp(((1+z)^{2K} − 1) log(1/η))`, so the tails
  `edgeTail`, `highTail` and the top-level corrections decay like `z^{-m}` with `m = k+1, k+2`.
-/
import SelfNormalized.Section812HighEdge
import SelfNormalized.Section813CountMGF

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem choose_mul_pow_le (N m : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (N.choose m : ℝ) * z ^ m ≤ (1 + z) ^ N := by
  rcases le_or_lt m N with h | h
  · rw [add_comm, add_pow]
    have hm : m ∈ range (N + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le h)
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun k => z ^ k * 1 ^ (N - k) *
      (N.choose k : ℝ)) (fun k _ => by positivity) hm)
    simp only [one_pow, mul_one]; ring
  · rw [Nat.choose_eq_zero_of_lt h, Nat.cast_zero, zero_mul]; positivity

variable {p : ℕ} {X : Type*}

theorem pow_count_eq_prod (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (a : ℝ) (x : X) :
    a ^ exCount V s S x = ∏ j ∈ S, (if s ≤ V x j then a else 1) := by
  unfold exCount
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]

theorem pow_count_measurable [MeasurableSpace X] {V : X → Fin p → ℝ} (hV : Measurable V) (s : ℝ)
    (S : Finset (Fin p)) (a : ℝ) : Measurable fun x => a ^ exCount V s S x := by
  simp_rw [pow_count_eq_prod]
  exact Finset.measurable_prod _ fun j _ => Measurable.ite
    (measurableSet_le measurable_const ((measurable_pi_apply j).comp hV)) measurable_const
      measurable_const

theorem count_le_card (V : X → Fin p → ℝ) (s : ℝ) (S : Finset (Fin p)) (x : X) :
    exCount V s S x ≤ S.card := Finset.card_filter_le _ _

/-- **Bonferroni tail by the count generating function** (AM–GM form of Cauchy–Schwarz). -/
theorem tail_amgm [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] {W : X → ℝ}
    (hW : Integrable W μ) (hW2 : Integrable (fun x => W x ^ 2) μ) {V : X → Fin p → ℝ}
    (hV : Measurable V) (s : ℝ) (S : Finset (Fin p)) (m : ℕ) {z c : ℝ} (hz : 0 < z) (hc : 0 < c) :
    ∑ J ∈ S.powersetCard m, ∫ x, |W x| * exInd V s J x ∂μ ≤
      (c * ∫ x, W x ^ 2 ∂μ + c⁻¹ * ∫ x, ((1 + z) ^ 2) ^ exCount V s S x ∂μ) / (2 * z ^ m) := by
  have hWa : ∀ J, Integrable (fun x => |W x| * exInd V s J x) μ := fun J => by
    have := hW.abs.bdd_mul' (c := 1) (exInd_measurable hV s J).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (exInd_nonneg V s J x)]; exact exInd_le_one V s J x)
    simpa [mul_comm] using this
  have hF2 : Integrable (fun x => ((1 + z) ^ 2) ^ exCount V s S x) μ := by
    refine (integrable_const (((1 + z) ^ 2) ^ S.card)).mono'
      (pow_count_measurable hV s S _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_right₀ (by nlinarith) (count_le_card V s S x)
  rw [← integral_finset_sum _ fun J _ => hWa J]
  have hzm : 0 < z ^ m := pow_pos hz m
  have hR : Integrable (fun x => (c * W x ^ 2 + c⁻¹ * ((1 + z) ^ 2) ^ exCount V s S x) /
      (2 * z ^ m)) μ := ((hW2.const_mul c).add (hF2.const_mul c⁻¹)).div_const _
  calc ∫ x, ∑ J ∈ S.powersetCard m, |W x| * exInd V s J x ∂μ
      ≤ ∫ x, (c * W x ^ 2 + c⁻¹ * ((1 + z) ^ 2) ^ exCount V s S x) / (2 * z ^ m) ∂μ := by
        refine integral_mono (integrable_finset_sum _ fun J _ => hWa J) hR fun x => ?_
        simp only
        rw [← Finset.mul_sum, count_S]
        set N := exCount V s S x
        have hb := choose_mul_pow_le N m hz.le
        have hF : ((1 + z) ^ 2) ^ N = ((1 + z) ^ N) ^ 2 := by rw [← pow_mul, ← pow_mul, mul_comm]
        rw [hF, le_div_iff₀ (by positivity)]
        have hcn : 0 ≤ (N.choose m : ℝ) := Nat.cast_nonneg _
        have ham : 2 * (|W x| * (1 + z) ^ N) ≤ c * W x ^ 2 + c⁻¹ * ((1 + z) ^ N) ^ 2 := by
          have hcc : c * c⁻¹ = 1 := mul_inv_cancel₀ hc.ne'
          have h0 : 0 ≤ c⁻¹ * (c * |W x| - (1 + z) ^ N) ^ 2 := by positivity
          have e : c⁻¹ * (c * |W x| - (1 + z) ^ N) ^ 2 =
              c * W x ^ 2 + c⁻¹ * ((1 + z) ^ N) ^ 2 - 2 * (|W x| * (1 + z) ^ N) := by
            have : |W x| ^ 2 = W x ^ 2 := sq_abs _
            calc c⁻¹ * (c * |W x| - (1 + z) ^ N) ^ 2
                = (c * c⁻¹) * c * |W x| ^ 2 + c⁻¹ * ((1 + z) ^ N) ^ 2 -
                    2 * (c * c⁻¹) * (|W x| * (1 + z) ^ N) := by ring
              _ = _ := by rw [hcc, this]; ring
          linarith
        calc |W x| * (N.choose m : ℝ) * (2 * z ^ m)
            = 2 * (|W x| * ((N.choose m : ℝ) * z ^ m)) := by ring
          _ ≤ 2 * (|W x| * (1 + z) ^ N) := by
              gcongr
          _ ≤ _ := ham
    _ = _ := by
        rw [integral_div, integral_add (hW2.const_mul c) (hF2.const_mul c⁻¹), integral_const_mul,
          integral_const_mul]

end Section811
end OrdinaryWildThreeHalves
