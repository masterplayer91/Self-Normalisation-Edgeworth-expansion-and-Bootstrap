/-
  Entrywise correlation on kept columns under a sixth moment (Theorem 4.2, no sub-Gaussianity).
  On the event that all clamped pair products and clamped means are within `δ` of their
  population values (Bernstein, union over `p²` pairs), every pair of kept columns
  (all entries `|x_ij| ≤ τ`) has `|corrS x j l − R_jl| ≤ 4(β + μ²)` with
  `β = δ + 4M₆/τ⁴`, `μ = δ + M₆/τ⁵`.  The cutoff `τ` may then shrink with `n`.
-/
import SelfNormalized.Section814Bernstein
import SelfNormalized.Section814CorrReduce

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- Data class with a sixth moment. -/
def dataClass6 {p : ℕ} (P : ProbabilityMeasure (Vec p)) (M κ K M₆ : ℝ) : Prop :=
  dataClass P M κ K ∧ ∀ j, Integrable (fun x : Vec p => (x j) ^ 6) (P : Measure (Vec p)) ∧
    (∫ x, (x j) ^ 6 ∂(P : Measure (Vec p))) ≤ M₆

theorem abs_clampT_le_abs (τ x : ℝ) (hτ : 0 ≤ τ) : |clampT τ x| ≤ |x| := by
  by_cases h : |x| ≤ τ
  · rw [clampT_eq τ x h]
  · push_neg at h; exact (abs_clampT_le τ x hτ).trans h.le

theorem sq_le_sixth_div {x τ : ℝ} (hτ : 0 < τ) (h : τ ^ 2 ≤ x ^ 2) : x ^ 2 ≤ x ^ 6 / τ ^ 4 := by
  rw [le_div_iff₀ (by positivity)]
  have h4 : τ ^ 4 ≤ x ^ 4 := by
    have : τ ^ 4 = (τ ^ 2) ^ 2 := by ring
    have h' : x ^ 4 = (x ^ 2) ^ 2 := by ring
    rw [this, h']; exact pow_le_pow_left₀ (by positivity) h 2
  have : x ^ 6 = x ^ 2 * x ^ 4 := by ring
  rw [this]; exact mul_le_mul_of_nonneg_left h4 (sq_nonneg x)

/-- Pointwise bias of the clamped product. -/
theorem prod_clamp_bias (τ a b : ℝ) (hτ : 0 < τ) :
    |a * b - clampT τ a * clampT τ b| ≤ 2 * (a ^ 6 + b ^ 6) / τ ^ 4 := by
  by_cases h : |a| ≤ τ ∧ |b| ≤ τ
  · rw [clampT_eq τ a h.1, clampT_eq τ b h.2, sub_self, abs_zero]; positivity
  · have ha := abs_clampT_le_abs τ a hτ.le
    have hb := abs_clampT_le_abs τ b hτ.le
    have h1 : |a * b - clampT τ a * clampT τ b| ≤ a ^ 2 + b ^ 2 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      have : |clampT τ a| * |clampT τ b| ≤ |a| * |b| :=
        mul_le_mul ha hb (abs_nonneg _) (abs_nonneg _)
      have : 2 * (|a| * |b|) ≤ a ^ 2 + b ^ 2 := by
        rw [← sq_abs a, ← sq_abs b]; nlinarith [sq_nonneg (|a| - |b|)]
      linarith
    refine h1.trans ?_
    have e6 : 0 ≤ a ^ 6 := by positivity
    have f6 : 0 ≤ b ^ 6 := by positivity
    have ea : 0 ≤ a ^ 6 / τ ^ 4 := by positivity
    have eb : 0 ≤ b ^ 6 / τ ^ 4 := by positivity
    have ediv : 2 * (a ^ 6 + b ^ 6) / τ ^ 4 = 2 * (a ^ 6 / τ ^ 4) + 2 * (b ^ 6 / τ ^ 4) := by ring
    rw [ediv]
    rcases le_total (a ^ 2) (b ^ 2) with hab | hab
    · -- the bigger one is b, and it exceeds τ
      have hbt : τ ^ 2 ≤ b ^ 2 := by
        rw [not_and_or] at h
        rcases h with h | h
        · push_neg at h
          have : τ ^ 2 ≤ a ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ hτ.le h.le 2
          linarith
        · push_neg at h; rw [← sq_abs b]; exact pow_le_pow_left₀ hτ.le h.le 2
      have := sq_le_sixth_div hτ hbt
      linarith
    · have hat : τ ^ 2 ≤ a ^ 2 := by
        rw [not_and_or] at h
        rcases h with h | h
        · push_neg at h; rw [← sq_abs a]; exact pow_le_pow_left₀ hτ.le h.le 2
        · push_neg at h
          have : τ ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ hτ.le h.le 2
          linarith
      have := sq_le_sixth_div hτ hat
      linarith

/-- Pointwise bias of the clamp. -/
theorem abs_sub_clampT_le_sixth (τ x : ℝ) (hτ : 0 < τ) : |x - clampT τ x| ≤ x ^ 6 / τ ^ 5 := by
  by_cases h : |x| ≤ τ
  · rw [clampT_eq τ x h, sub_self, abs_zero]; positivity
  · push_neg at h
    refine (abs_sub_clampT_le τ x hτ.le).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have h5 : τ ^ 5 ≤ |x| ^ 5 := pow_le_pow_left₀ hτ.le h.le 5
    have : x ^ 6 = |x| * |x| ^ 5 := by
      rw [show x ^ 6 = |x| ^ 6 by rw [← Even.pow_abs (⟨3, by norm_num⟩ : Even 6)]]; ring
    rw [this]; exact mul_le_mul_of_nonneg_left h5 (abs_nonneg _)

/-- Centred second moment is at most the raw second moment (bounded functions). -/
theorem var_le_second {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {h : α → ℝ} (hh : Measurable h) {c : ℝ} (hb : ∀ y, |h y| ≤ c) :
    ∫ y, (h y - ∫ z, h z ∂μ) ^ 2 ∂μ ≤ ∫ y, h y ^ 2 ∂μ := by
  have i1 : Integrable h μ := (integrable_const c).mono' hh.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hb y)
  have i2 : Integrable (fun y => h y ^ 2) μ := (integrable_const (c ^ 2)).mono'
    (hh.pow_const 2).aestronglyMeasurable (Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2)
  set m := ∫ z, h z ∂μ
  have e : (fun y => (h y - m) ^ 2) = fun y => h y ^ 2 - 2 * m * h y + m ^ 2 := by
    funext y; ring
  have h1 := integral_add (μ := μ) (i2.sub (i1.const_mul (2 * m))) (integrable_const (m ^ 2))
  have h2 := integral_sub (μ := μ) i2 (i1.const_mul (2 * m))
  simp only [Pi.add_apply, Pi.sub_apply] at h1 h2
  rw [e, h1, h2, integral_const_mul]
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg m]

/-- Deterministic step: correlation from averages. -/
theorem corr_close {a aj al mj ml R β μ : ℝ} (hR : |R| ≤ 1) (ha : |a - R| ≤ β)
    (haj : |aj - 1| ≤ β) (hal : |al - 1| ≤ β) (hmj : |mj| ≤ μ) (hml : |ml| ≤ μ)
    (hη : β + μ ^ 2 ≤ 1 / 2) :
    |(a - mj * ml) / Real.sqrt ((aj - mj ^ 2) * (al - ml ^ 2)) - R| ≤ 4 * (β + μ ^ 2) := by
  set η := β + μ ^ 2 with hηd
  have hμ0 : 0 ≤ μ := (abs_nonneg _).trans hmj
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans ha
  have hmm : |mj * ml| ≤ μ ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hmj hml (abs_nonneg _) hμ0
  have hmj2 : mj ^ 2 ≤ μ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hmj 2
  have hml2 : ml ^ 2 ≤ μ ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hml 2
  have hq : |a - mj * ml - R| ≤ η := by
    have := abs_sub (a - R) (mj * ml)
    calc |a - mj * ml - R| = |(a - R) - mj * ml| := by ring_nf
      _ ≤ |a - R| + |mj * ml| := abs_sub _ _
      _ ≤ η := by linarith
  have dj1 : 1 - η ≤ aj - mj ^ 2 := by have := (abs_le.mp haj).1; nlinarith [sq_nonneg mj]
  have dj2 : aj - mj ^ 2 ≤ 1 + η := by have := (abs_le.mp haj).2; nlinarith [sq_nonneg mj, sq_nonneg μ]
  have dl1 : 1 - η ≤ al - ml ^ 2 := by have := (abs_le.mp hal).1; nlinarith [sq_nonneg ml]
  have dl2 : al - ml ^ 2 ≤ 1 + η := by have := (abs_le.mp hal).2; nlinarith [sq_nonneg ml, sq_nonneg μ]
  have hη0 : 0 ≤ η := by positivity
  set s := Real.sqrt ((aj - mj ^ 2) * (al - ml ^ 2))
  have hs1 : 1 - η ≤ s := by
    rw [show 1 - η = Real.sqrt ((1 - η) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul dj1 dl1 (by linarith) (by linarith)]
  have hs2 : s ≤ 1 + η := by
    rw [show 1 + η = Real.sqrt ((1 + η) ^ 2) by rw [Real.sqrt_sq (by linarith)]]
    apply Real.sqrt_le_sqrt
    nlinarith [mul_le_mul dj2 dl2 (by linarith) (by linarith)]
  have hs0 : 0 < s := by linarith
  have e : (a - mj * ml) / s - R = ((a - mj * ml - R) + R * (1 - s)) / s := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
  have h1s : |1 - s| ≤ η := by rw [abs_le]; constructor <;> linarith
  have : |a - mj * ml - R + R * (1 - s)| ≤ 2 * η := by
    calc _ ≤ |a - mj * ml - R| + |R * (1 - s)| := abs_add _ _
      _ = |a - mj * ml - R| + |R| * |1 - s| := by rw [abs_mul]
      _ ≤ η + 1 * η := by
          have := mul_le_mul hR h1s (abs_nonneg _) zero_le_one
          linarith
      _ = 2 * η := by ring
  nlinarith

theorem sum_dev_mul {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p) :
    ∑ i, dev x i j * dev x i l =
      n * ((∑ i, x i j * x i l) / n - (∑ i, x i j) / n * ((∑ i, x i l) / n)) := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp only [dev, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp; ring

theorem sum_dev_sq {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j : Fin p) :
    ∑ i, dev x i j ^ 2 = n * ((∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2) := by
  have := sum_dev_mul hn x j j
  simp only [← sq] at this; rw [this]

/-- `corrS` in terms of raw averages. -/
theorem corrS_eq_avg {n p : ℕ} (hn : 0 < n) (x : Rows n p) (j l : Fin p)
    (hj : 0 < (∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2)
    (hl : 0 < (∑ i, x i l ^ 2) / n - ((∑ i, x i l) / n) ^ 2) :
    corrS x j l = ((∑ i, x i j * x i l) / n - (∑ i, x i j) / n * ((∑ i, x i l) / n)) /
      Real.sqrt (((∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2) *
        ((∑ i, x i l ^ 2) / n - ((∑ i, x i l) / n) ^ 2)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  unfold corrS colA
  have e : ∀ i, dev x i j / Real.sqrt (∑ k, dev x k j ^ 2) * (dev x i l / Real.sqrt (∑ k, dev x k l ^ 2)) =
      dev x i j * dev x i l / (Real.sqrt (∑ k, dev x k j ^ 2) * Real.sqrt (∑ k, dev x k l ^ 2)) := by
    intro i; rw [div_mul_div_comm]
  simp only [e, ← sum_div]
  rw [sum_dev_mul hn, sum_dev_sq hn, sum_dev_sq hn, ← Real.sqrt_mul (by positivity),
    show (n : ℝ) * ((∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2) *
      (n * ((∑ i, x i l ^ 2) / n - ((∑ i, x i l) / n) ^ 2)) = n ^ 2 *
      (((∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2) *
        ((∑ i, x i l ^ 2) / n - ((∑ i, x i l) / n) ^ 2)) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hn'.le]
  rw [mul_div_mul_left _ _ hn'.ne']

section Pop
variable {p : ℕ} (P : ProbabilityMeasure (Vec p))

theorem integrable_pair {M κ K : ℝ} (data : dataClass P M κ K) (j l : Fin p) :
    Integrable (fun y : Vec p => y j * y l) (P : Measure (Vec p)) := by
  have hj := (integrable_of_fourth (measurable_pi_apply j) (data.1 j).2.2.1).2
  have hl := (integrable_of_fourth (measurable_pi_apply l) (data.1 l).2.2.1).2
  refine ((hj.add hl)).mono' ((measurable_pi_apply j).mul (measurable_pi_apply l)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|y j| - |y l|), sq_abs (y j), sq_abs (y l), abs_nonneg (y j), abs_nonneg (y l)]

theorem pop_corr_le_one {M κ K : ℝ} (data : dataClass P M κ K) (j l : Fin p) :
    |∫ y, y j * y l ∂(P : Measure (Vec p))| ≤ 1 := by
  have hj := (integrable_of_fourth (measurable_pi_apply j) (data.1 j).2.2.1).2
  have hl := (integrable_of_fourth (measurable_pi_apply l) (data.1 l).2.2.1).2
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ y, |y j * y l| ∂(P : Measure (Vec p)) ≤
      ∫ y, ((y j) ^ 2 + (y l) ^ 2) / 2 ∂(P : Measure (Vec p)) :=
    integral_mono (integrable_pair P data j l).abs ((hj.add hl).div_const 2) fun y => by
      rw [abs_mul]
      nlinarith [sq_nonneg (|y j| - |y l|), sq_abs (y j), sq_abs (y l)]
  rw [integral_div, integral_add hj hl, (data.1 j).2.1, (data.1 l).2.1] at this
  linarith

theorem pop_prod_bias {M κ K M₆ τ : ℝ} (data : dataClass6 P M κ K M₆) (hτ : 0 < τ) (j l : Fin p) :
    |∫ y, clampT τ (y j) * clampT τ (y l) ∂(P : Measure (Vec p)) -
      ∫ y, y j * y l ∂(P : Measure (Vec p))| ≤ 4 * M₆ / τ ^ 4 := by
  have i6j := (data.2 j).1
  have i6l := (data.2 l).1
  have hcm : ∀ j, Measurable fun y : Vec p => clampT τ (y j) :=
    fun j => (clampT_measurable τ).comp (measurable_pi_apply j)
  have ic : Integrable (fun y : Vec p => clampT τ (y j) * clampT τ (y l)) (P : Measure (Vec p)) :=
    (integrable_const (τ * τ)).mono' ((hcm j).mul (hcm l)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (abs_clampT_le τ _ hτ.le) (abs_clampT_le τ _ hτ.le) (abs_nonneg _) hτ.le)
  rw [← integral_sub ic (integrable_pair P data.1 j l)]
  refine (abs_integral_le_integral_abs).trans ?_
  have : ∫ y, |clampT τ (y j) * clampT τ (y l) - y j * y l| ∂(P : Measure (Vec p)) ≤
      ∫ y, 2 * ((y j) ^ 6 + (y l) ^ 6) / τ ^ 4 ∂(P : Measure (Vec p)) :=
    integral_mono (ic.sub (integrable_pair P data.1 j l)).abs
      (((i6j.add i6l).const_mul 2).div_const _) fun y => by
        rw [abs_sub_comm]; exact prod_clamp_bias τ _ _ hτ
  rw [integral_div, integral_const_mul, integral_add i6j i6l] at this
  have h6 := add_le_add (data.2 j).2 (data.2 l).2
  have : 2 * (∫ y, (y j) ^ 6 ∂(P : Measure (Vec p)) + ∫ y, (y l) ^ 6 ∂(P : Measure (Vec p))) / τ ^ 4
      ≤ 4 * M₆ / τ ^ 4 := div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

theorem pop_mean_bias {M κ K M₆ τ : ℝ} (data : dataClass6 P M κ K M₆) (hτ : 0 < τ) (j : Fin p) :
    |∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| ≤ M₆ / τ ^ 5 := by
  have i1 := (integrable_of_fourth (measurable_pi_apply j) (data.1.1 j).2.2.1).1
  have hcm : Measurable fun y : Vec p => clampT τ (y j) := (clampT_measurable τ).comp (measurable_pi_apply j)
  have ic : Integrable (fun y : Vec p => clampT τ (y j)) (P : Measure (Vec p)) :=
    (integrable_const τ).mono' hcm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact abs_clampT_le τ _ hτ.le)
  have e : ∫ y, clampT τ (y j) ∂(P : Measure (Vec p)) =
      -∫ y, (y j - clampT τ (y j)) ∂(P : Measure (Vec p)) := by
    rw [integral_sub i1 ic, (data.1.1 j).1]; ring
  rw [e, abs_neg]
  refine (abs_integral_le_integral_abs).trans ?_
  have hle : ∫ y, |y j - clampT τ (y j)| ∂(P : Measure (Vec p)) ≤
      ∫ y, (y j) ^ 6 / τ ^ 5 ∂(P : Measure (Vec p)) :=
    integral_mono (i1.sub ic).abs ((data.2 j).1.div_const _) fun y => abs_sub_clampT_le_sixth τ _ hτ
  rw [integral_div] at hle
  exact hle.trans (div_le_div_of_nonneg_right (data.2 j).2 (by positivity))

end Pop

/-- The correlation event: clamped pair products and clamped means within `δ`. -/
def corrEvent {n p : ℕ} (P : ProbabilityMeasure (Vec p)) (τ δ : ℝ) : Set (Rows n p) :=
  {x | (∀ j l, |(∑ i, clampT τ (x i j) * clampT τ (x i l)) / n -
      ∫ y, clampT τ (y j) * clampT τ (y l) ∂(P : Measure (Vec p))| ≤ δ) ∧
    ∀ j, |(∑ i, clampT τ (x i j)) / n - ∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| ≤ δ}

theorem corr_event_compl_le {n p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K : ℝ}
    (data : dataClass P M κ K) (hM : 0 < M) (hn : 0 < n) {τ δ : ℝ} (hτ : 0 < τ) (hδ : 0 ≤ δ) :
    (sample P n).real (corrEvent P τ δ)ᶜ ≤
      (p : ℝ) ^ 2 * (2 * (Real.exp (-(n * δ ^ 2 / (4 * M))) + Real.exp (-(n * δ / (2 * (2 * τ ^ 2)))))) +
      p * (2 * (Real.exp (-(n * δ ^ 2 / (4 * 1))) + Real.exp (-(n * δ / (2 * (2 * τ)))))) := by
  have hcm : ∀ j, Measurable fun y : Vec p => clampT τ (y j) :=
    fun j => (clampT_measurable τ).comp (measurable_pi_apply j)
  have hcb : ∀ y : Vec p, ∀ j, |clampT τ (y j)| ≤ τ := fun y j => abs_clampT_le τ _ hτ.le
  set Q : Fin p → Fin p → Set (Rows n p) := fun j l => {x | δ < |(∑ i, clampT τ (x i j) * clampT τ (x i l)) / n -
      ∫ y, clampT τ (y j) * clampT τ (y l) ∂(P : Measure (Vec p))|}
  set Mn : Fin p → Set (Rows n p) := fun j => {x | δ < |(∑ i, clampT τ (x i j)) / n -
      ∫ y, clampT τ (y j) ∂(P : Measure (Vec p))|}
  have hsub : (corrEvent (n := n) P τ δ)ᶜ ⊆ (⋃ jl : Fin p × Fin p, Q jl.1 jl.2) ∪ ⋃ j, Mn j := by
    intro x hx
    simp only [corrEvent, Set.mem_compl_iff, Set.mem_setOf_eq, not_and_or, not_forall, not_le] at hx
    simp only [Set.mem_union, Set.mem_iUnion]
    rcases hx with ⟨j, l, h⟩ | ⟨j, h⟩
    · exact Or.inl ⟨(j, l), h⟩
    · exact Or.inr ⟨j, h⟩
  have hpair : ∀ j l, (sample P n).real (Q j l) ≤
      2 * (Real.exp (-(n * δ ^ 2 / (4 * M))) + Real.exp (-(n * δ / (2 * (2 * τ ^ 2))))) := by
    intro j l
    have hb : ∀ y : Vec p, |clampT τ (y j) * clampT τ (y l)| ≤ τ ^ 2 := fun y => by
      rw [abs_mul, sq]; exact mul_le_mul (hcb y j) (hcb y l) (abs_nonneg _) hτ.le
    have hE : |∫ y, clampT τ (y j) * clampT τ (y l) ∂(P : Measure (Vec p))| ≤ τ ^ 2 := by
      refine (abs_integral_le_integral_abs).trans ?_
      calc _ ≤ ∫ _y, τ ^ 2 ∂(P : Measure (Vec p)) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun y => hb y)
        _ = τ ^ 2 := by simp
    refine bernstein_avg P hn ((hcm j).mul (hcm l)) (by positivity) hM (fun y => ?_) ?_ hδ
    · have := abs_sub (clampT τ (y j) * clampT τ (y l)) (∫ y, clampT τ (y j) * clampT τ (y l) ∂(P : Measure (Vec p)))
      linarith [hb y]
    · refine (var_le_second ((hcm j).mul (hcm l)) hb).trans ?_
      obtain ⟨_, _, h4j, m4j⟩ := data.1 j
      obtain ⟨_, _, h4l, m4l⟩ := data.1 l
      have : ∫ y, (clampT τ (y j) * clampT τ (y l)) ^ 2 ∂(P : Measure (Vec p)) ≤
          ∫ y, ((y j) ^ 4 + (y l) ^ 4) / 2 ∂(P : Measure (Vec p)) := by
        refine integral_mono ?_ ((h4j.add h4l).div_const 2) fun y => ?_
        · refine (integrable_const ((τ ^ 2) ^ 2)).mono' (((hcm j).mul (hcm l)).pow_const 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hb y) 2
        · have a1 := abs_clampT_le_abs τ (y j) hτ.le
          have a2 := abs_clampT_le_abs τ (y l) hτ.le
          have s1 : clampT τ (y j) ^ 2 ≤ (y j) ^ 2 := by
            rw [← sq_abs, ← sq_abs (y j)]; exact pow_le_pow_left₀ (abs_nonneg _) a1 2
          have s2 : clampT τ (y l) ^ 2 ≤ (y l) ^ 2 := by
            rw [← sq_abs, ← sq_abs (y l)]; exact pow_le_pow_left₀ (abs_nonneg _) a2 2
          have : (clampT τ (y j) * clampT τ (y l)) ^ 2 ≤ (y j) ^ 2 * (y l) ^ 2 := by
            rw [mul_pow]; exact mul_le_mul s1 s2 (sq_nonneg _) (sq_nonneg _)
          nlinarith [sq_nonneg ((y j) ^ 2 - (y l) ^ 2)]
      rw [integral_div, integral_add h4j h4l] at this
      linarith
  have hmean : ∀ j, (sample P n).real (Mn j) ≤
      2 * (Real.exp (-(n * δ ^ 2 / (4 * 1))) + Real.exp (-(n * δ / (2 * (2 * τ))))) := by
    intro j
    have hE : |∫ y, clampT τ (y j) ∂(P : Measure (Vec p))| ≤ τ := by
      refine (abs_integral_le_integral_abs).trans ?_
      calc _ ≤ ∫ _y, τ ∂(P : Measure (Vec p)) :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (integrable_const _) (Filter.Eventually.of_forall fun y => hcb y j)
        _ = τ := by simp
    refine bernstein_avg P hn (hcm j) (by positivity) one_pos (fun y => ?_) ?_ hδ
    · have := abs_sub (clampT τ (y j)) (∫ y, clampT τ (y j) ∂(P : Measure (Vec p)))
      linarith [hcb y j]
    · refine (var_le_second (hcm j) (fun y => hcb y j)).trans ?_
      obtain ⟨_, m2, h4j, _⟩ := data.1 j
      have h2 := (integrable_of_fourth (measurable_pi_apply j) h4j).2
      have : ∫ y, clampT τ (y j) ^ 2 ∂(P : Measure (Vec p)) ≤ ∫ y, (y j) ^ 2 ∂(P : Measure (Vec p)) := by
        refine integral_mono ?_ h2 fun y => ?_
        · refine (integrable_const (τ ^ 2)).mono' ((hcm j).pow_const 2).aestronglyMeasurable
            (Filter.Eventually.of_forall fun y => ?_)
          rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hcb y j) 2
        · rw [← sq_abs, ← sq_abs (y j)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_clampT_le_abs τ (y j) hτ.le) 2
      linarith
  calc (sample P n).real (corrEvent P τ δ)ᶜ
      ≤ (sample P n).real ((⋃ jl : Fin p × Fin p, Q jl.1 jl.2) ∪ ⋃ j, Mn j) := measureReal_mono hsub
    _ ≤ (sample P n).real (⋃ jl : Fin p × Fin p, Q jl.1 jl.2) + (sample P n).real (⋃ j, Mn j) :=
        measureReal_union_le _ _
    _ ≤ ∑ jl : Fin p × Fin p, (sample P n).real (Q jl.1 jl.2) + ∑ j, (sample P n).real (Mn j) :=
        add_le_add (measureReal_iUnion_fintype_le _) (measureReal_iUnion_fintype_le _)
    _ ≤ ∑ _jl : Fin p × Fin p, 2 * (Real.exp (-(n * δ ^ 2 / (4 * M))) +
            Real.exp (-(n * δ / (2 * (2 * τ ^ 2))))) +
          ∑ _j : Fin p, 2 * (Real.exp (-(n * δ ^ 2 / (4 * 1))) + Real.exp (-(n * δ / (2 * (2 * τ))))) :=
        add_le_add (sum_le_sum fun jl _ => hpair jl.1 jl.2) (sum_le_sum fun j _ => hmean j)
    _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
        push_cast; ring

/-- **Entrywise correlation on kept columns.** -/
theorem corr_on_event {n p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K M₆ : ℝ}
    (data : dataClass6 P M κ K M₆) (hn : 0 < n) {τ δ : ℝ} (hτ : 0 < τ)
    (x : Rows n p) (hx : x ∈ corrEvent P τ δ) {j l : Fin p}
    (kj : ∀ i, |x i j| ≤ τ) (kl : ∀ i, |x i l| ≤ τ)
    (hη : (δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2 ≤ 1 / 2) :
    ((n : ℝ) / 2 ≤ ∑ i, dev x i j ^ 2) ∧
    |corrS x j l - ∫ y, y j * y l ∂(P : Measure (Vec p))| ≤
      4 * ((δ + 4 * M₆ / τ ^ 4) + (δ + M₆ / τ ^ 5) ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have cj : ∀ i, clampT τ (x i j) = x i j := fun i => clampT_eq τ _ (kj i)
  have cl : ∀ i, clampT τ (x i l) = x i l := fun i => clampT_eq τ _ (kl i)
  have pair : ∀ a b, (∀ i, clampT τ (x i a) = x i a) → (∀ i, clampT τ (x i b) = x i b) →
      |(∑ i, x i a * x i b) / n - ∫ y, y a * y b ∂(P : Measure (Vec p))| ≤ δ + 4 * M₆ / τ ^ 4 := by
    intro a b ca cb
    have h1 := hx.1 a b
    simp only [ca, cb] at h1
    have h2 := pop_prod_bias P data hτ a b
    have := abs_sub_le ((∑ i, x i a * x i b) / n)
      (∫ y, clampT τ (y a) * clampT τ (y b) ∂(P : Measure (Vec p))) (∫ y, y a * y b ∂(P : Measure (Vec p)))
    linarith
  have mean : ∀ a, (∀ i, clampT τ (x i a) = x i a) → |(∑ i, x i a) / n| ≤ δ + M₆ / τ ^ 5 := by
    intro a ca
    have h1 := hx.2 a
    simp only [ca] at h1
    have h2 := pop_mean_bias P data hτ a
    have := abs_sub_abs_le_abs_sub ((∑ i, x i a) / n) (∫ y, clampT τ (y a) ∂(P : Measure (Vec p)))
    linarith
  have one : ∀ a, ∫ y, y a * y a ∂(P : Measure (Vec p)) = 1 := fun a => by
    have := (data.1.1 a).2.1; simp only [← sq]; exact this
  have sqa : ∀ a, (∀ i, clampT τ (x i a) = x i a) →
      |(∑ i, x i a ^ 2) / n - 1| ≤ δ + 4 * M₆ / τ ^ 4 := fun a ca => by
    have := pair a a ca ca; simp only [← sq] at this; rwa [(data.1.1 a).2.1] at this
  set β := δ + 4 * M₆ / τ ^ 4
  set μ := δ + M₆ / τ ^ 5
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (sqa j cj)
  have dpos : ∀ a, (∀ i, clampT τ (x i a) = x i a) →
      0 < (∑ i, x i a ^ 2) / n - ((∑ i, x i a) / n) ^ 2 := fun a ca => by
    have h1 := (abs_le.mp (sqa a ca)).1
    have h2 : ((∑ i, x i a) / n) ^ 2 ≤ μ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mean a ca) 2
    nlinarith
  refine ⟨?_, ?_⟩
  · rw [sum_dev_sq hn]
    have h1 := (abs_le.mp (sqa j cj)).1
    have h2 : ((∑ i, x i j) / n) ^ 2 ≤ μ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (mean j cj) 2
    have : 1 / 2 ≤ (∑ i, x i j ^ 2) / n - ((∑ i, x i j) / n) ^ 2 := by linarith
    nlinarith
  · rw [corrS_eq_avg hn x j l (dpos j cj) (dpos l cl)]
    exact corr_close (pop_corr_le_one P data.1 j l) (pair j l cj cl) (sqa j cj) (sqa l cl)
      (mean j cj) (mean l cl) hη

end Section811
end OrdinaryWildThreeHalves
