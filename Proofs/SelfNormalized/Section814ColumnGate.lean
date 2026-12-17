/-
  Column controls for the gate. `clampT τ` is the 1-Lipschitz clamp to `[-τ, τ]`. The empirical
  variance contracts under 1-Lipschitz maps, so the column energy `Σ_i dev x i j²` is at least
  `n (avg clamp² − (avg clamp)²)`; the clamped population moments are within `M/τ²`, `M/τ³` of
  `1`, `0` for standardized data with fourth moment `M`.
-/
import SelfNormalized.Section814InnerFactory

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- The clamp to `[-τ, τ]`. -/
def clampT (τ x : ℝ) : ℝ := max (-τ) (min x τ)

theorem clampT_lip (τ a b : ℝ) (hτ : 0 ≤ τ) : |clampT τ a - clampT τ b| ≤ |a - b| := by
  unfold clampT
  rw [max_comm (-τ), max_comm (-τ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  simp

theorem abs_clampT_le (τ x : ℝ) (hτ : 0 ≤ τ) : |clampT τ x| ≤ τ := by
  unfold clampT
  rw [abs_le]; constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_right _ _)

theorem clampT_eq (τ x : ℝ) (h : |x| ≤ τ) : clampT τ x = x := by
  unfold clampT
  rw [abs_le] at h
  rw [min_eq_left h.2, max_eq_right h.1]

theorem abs_sub_clampT_le (τ x : ℝ) (hτ : 0 ≤ τ) : |x - clampT τ x| ≤ |x| := by
  unfold clampT
  rcases le_total x τ with h1 | h1
  · rw [min_eq_left h1]
    rcases le_total (-τ) x with h3 | h3
    · rw [max_eq_right h3]; simp
    · rw [max_eq_left h3, abs_le]; constructor <;> cases abs_cases x <;> linarith
  · rw [min_eq_right h1, max_eq_right (by linarith : -τ ≤ τ), abs_le]
    constructor <;> cases abs_cases x <;> linarith

theorem clampT_measurable (τ : ℝ) : Measurable (clampT τ) := by
  unfold clampT; fun_prop

/-- Pairwise form of the empirical variance. -/
theorem sum_sq_dev_pairs {n : ℕ} (a : Fin n → ℝ) :
    ∑ i, ∑ k, (a i - a k) ^ 2 = 2 * n * ∑ i, (a i - (∑ k, a k) / n) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have e1 : ∑ i, ∑ k, (a i - a k) ^ 2 = 2 * n * ∑ i, a i ^ 2 - 2 * (∑ i, a i) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ← sum_mul, mul_assoc]
    ring
  have e2 : ∑ i, (a i - (∑ k, a k) / n) ^ 2 = ∑ i, a i ^ 2 - (∑ i, a i) ^ 2 / n := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    field_simp; ring
  rw [e1, e2]; field_simp; ring

/-- **Variance contraction** under a 1-Lipschitz map. -/
theorem var_contract {n : ℕ} (a : Fin n → ℝ) (φ : ℝ → ℝ) (hφ : ∀ u v, |φ u - φ v| ≤ |u - v|) :
    ∑ i, (φ (a i) - (∑ k, φ (a k)) / n) ^ 2 ≤ ∑ i, (a i - (∑ k, a k) / n) ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hpos : (0 : ℝ) < 2 * n := by positivity
  have h := sum_sq_dev_pairs a
  have h' := sum_sq_dev_pairs (fun i => φ (a i))
  have hle : ∑ i, ∑ k, (φ (a i) - φ (a k)) ^ 2 ≤ ∑ i, ∑ k, (a i - a k) ^ 2 :=
    sum_le_sum fun i _ => sum_le_sum fun k _ => by
      have := hφ (a i) (a k)
      rw [← sq_abs, ← sq_abs (a i - a k)]
      exact pow_le_pow_left₀ (abs_nonneg _) this 2
  rw [h, h'] at hle
  exact le_of_mul_le_mul_left hle hpos

/-- **Column energy from clamped averages.** -/
theorem dev_energy_ge {n p : ℕ} (x : Rows n p) (j : Fin p) {τ : ℝ} (hτ : 0 ≤ τ) :
    (n : ℝ) * ((∑ i, clampT τ (x i j) ^ 2) / n - ((∑ i, clampT τ (x i j)) / n) ^ 2) ≤
      ∑ i, dev x i j ^ 2 := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hc := var_contract (fun i => x i j) (clampT τ) (fun u v => clampT_lip τ u v hτ)
  have e : (n : ℝ) * ((∑ i, clampT τ (x i j) ^ 2) / n - ((∑ i, clampT τ (x i j)) / n) ^ 2) =
      ∑ i, (clampT τ (x i j) - (∑ k, clampT τ (x k j)) / n) ^ 2 := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← sum_mul, ← mul_sum]
    field_simp; ring
  rw [e]
  refine hc.trans (le_of_eq ?_)
  unfold dev; rfl

theorem sq_sub_clampT_sq_le (τ x : ℝ) (hτ : 0 < τ) : x ^ 2 - clampT τ x ^ 2 ≤ x ^ 4 / τ ^ 2 := by
  by_cases h : |x| ≤ τ
  · rw [clampT_eq τ x h, sub_self]; positivity
  · push_neg at h
    have hc : 0 ≤ clampT τ x ^ 2 := sq_nonneg _
    have hx2 : τ ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ hτ.le h.le 2
    have : x ^ 2 ≤ x ^ 4 / τ ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hx2 (sq_nonneg x)
    linarith

theorem abs_sub_clampT_le_fourth (τ x : ℝ) (hτ : 0 < τ) : |x - clampT τ x| ≤ x ^ 4 / τ ^ 3 := by
  by_cases h : |x| ≤ τ
  · rw [clampT_eq τ x h, sub_self, abs_zero]; positivity
  · push_neg at h
    refine (abs_sub_clampT_le τ x hτ.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h3 : τ ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ hτ.le h.le 3
    have : x ^ 4 = |x| * |x| ^ 3 := by
      rw [show x ^ 4 = |x| ^ 4 by rw [← Even.pow_abs (⟨2, by norm_num⟩ : Even 4)]]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)

theorem integrable_of_fourth {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : Measurable X) (h4 : Integrable (fun y => X y ^ 4) μ) :
    Integrable X μ ∧ Integrable (fun y => X y ^ 2) μ := by
  have hb : Integrable (fun y => 1 + X y ^ 4) μ := (integrable_const 1).add h4
  constructor
  · refine hb.mono' hX.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs]
    have : |X y| ≤ 1 + X y ^ 4 := by
      have h1 := sq_nonneg (X y ^ 2 - 1); have h2 := sq_nonneg (|X y| - 1)
      have : X y ^ 2 = |X y| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (X y)]
    exact this
  · refine hb.mono' (hX.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (X y ^ 2 - 1)]

/-- **Clamped population moments.** -/
theorem clamp_moments {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {X : α → ℝ} (hX : Measurable X) (h4 : Integrable (fun y => X y ^ 4) μ) {M τ : ℝ} (hτ : 0 < τ)
    (hm0 : ∫ y, X y ∂μ = 0) (hm2 : ∫ y, X y ^ 2 ∂μ = 1) (hm4 : ∫ y, X y ^ 4 ∂μ ≤ M) :
    1 - M / τ ^ 2 ≤ ∫ y, clampT τ (X y) ^ 2 ∂μ ∧ |∫ y, clampT τ (X y) ∂μ| ≤ M / τ ^ 3 := by
  obtain ⟨h1, h2⟩ := integrable_of_fourth hX h4
  have hcm : Measurable fun y => clampT τ (X y) := (clampT_measurable τ).comp hX
  have hcb : ∀ y, |clampT τ (X y)| ≤ τ := fun y => abs_clampT_le τ _ hτ.le
  have ic1 : Integrable (fun y => clampT τ (X y)) μ :=
    (integrable_const τ).mono' hcm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hcb y)
  have ic2 : Integrable (fun y => clampT τ (X y) ^ 2) μ :=
    (integrable_const (τ ^ 2)).mono' (hcm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcb y) 2)
  constructor
  · have hle : ∫ y, (X y ^ 2 - clampT τ (X y) ^ 2) ∂μ ≤ ∫ y, X y ^ 4 / τ ^ 2 ∂μ :=
      integral_mono (h2.sub ic2) (h4.div_const _) fun y => sq_sub_clampT_sq_le τ _ hτ
    rw [integral_sub h2 ic2, hm2, integral_div] at hle
    have : (∫ y, X y ^ 4 ∂μ) / τ ^ 2 ≤ M / τ ^ 2 := div_le_div_of_nonneg_right hm4 (by positivity)
    linarith
  · have e : ∫ y, clampT τ (X y) ∂μ = -∫ y, (X y - clampT τ (X y)) ∂μ := by
      rw [integral_sub h1 ic1, hm0]; ring
    rw [e, abs_neg]
    refine (abs_integral_le_integral_abs).trans ?_
    have hle : ∫ y, |X y - clampT τ (X y)| ∂μ ≤ ∫ y, X y ^ 4 / τ ^ 3 ∂μ :=
      integral_mono (h1.sub ic1).abs (h4.div_const _) fun y => abs_sub_clampT_le_fourth τ _ hτ
    rw [integral_div] at hle
    exact hle.trans (div_le_div_of_nonneg_right hm4 (by positivity))

/-- **Column energy on the gate.** If the full-sample clamped averages are within `δ` of their
population values, the column energy is at least `n(1 − M/τ² − δ − (M/τ³ + δ)²)`. -/
theorem dev_energy_gate {n p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K : ℝ}
    (data : dataClass P M κ K) (x : Rows n p) (j : Fin p) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ)
    (h2 : |blockAverage univ (fun y : Vec p => clampT τ (y j) ^ 2) x -
      ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p))| ≤ δ)
    (h1 : |blockAverage univ (fun y : Vec p => clampT τ (y j)) x -
      ∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| ≤ δ) :
    (n : ℝ) * (1 - M / τ ^ 2 - δ - (M / τ ^ 3 + δ) ^ 2) ≤ ∑ i, dev x i j ^ 2 := by
  obtain ⟨hm0, hm2, h4, hm4⟩ := data.1 j
  have hX : Measurable fun y : Vec p => y j := measurable_pi_apply j
  obtain ⟨c2, c1⟩ := clamp_moments (μ := (P : Measure (Vec p))) hX h4 hτ hm0 hm2 hm4
  have hE := dev_energy_ge x j hτ.le
  unfold blockAverage at h1 h2
  set a2 := (∑ i, clampT τ (x i j) ^ 2) / n
  set a1 := (∑ i, clampT τ (x i j)) / n
  have ha2 : 1 - M / τ ^ 2 - δ ≤ a2 := by
    have := (abs_le.mp h2).1; linarith
  have ha1 : |a1| ≤ M / τ ^ 3 + δ := by
    have := abs_sub_abs_le_abs_sub a1 (∫ y, clampT τ (y j) ∂(P : Measure (Vec p)))
    linarith
  have hsq : a1 ^ 2 ≤ (M / τ ^ 3 + δ) ^ 2 := by
    rw [← sq_abs a1]; exact pow_le_pow_left₀ (abs_nonneg _) ha1 2
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have : (n : ℝ) * (1 - M / τ ^ 2 - δ - (M / τ ^ 3 + δ) ^ 2) ≤ n * (a2 - a1 ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hn
  linarith

end Section811
end OrdinaryWildThreeHalves
