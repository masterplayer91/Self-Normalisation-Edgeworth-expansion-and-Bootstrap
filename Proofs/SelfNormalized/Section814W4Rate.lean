/-
  (W4) route, explicit sizes. The tilted row mean is `O(|τ|)`, so the tilted mean of `Q_b` is
  `O(s Σ|bᵢ|³)`; with `ε = 1/(2(B²+1)√m₄)` the half factors are `O(m₄ + s²m₃²)`; every unit column
  with small entries splits into two halves of mass at least `1/4`; and the per-column strip is
  `e^{-s²/2}` times an explicit `O(s(m₄ + s²m₃²) + floor)`.
-/
import SelfNormalized.Section814W4Fubini

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

theorem tiltNorm_ge_one {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (τ : ℝ) :
    1 ≤ tiltNorm ν τ := by
  have hsupp := weight_support weights
  have iW : Integrable (fun w : ℝ => w) (ν : Measure ℝ) :=
    (integrable_const B).mono' measurable_id.aestronglyMeasurable
      (hsupp.mono fun w hw => by rw [Real.norm_eq_abs]; exact hw)
  have iA := exp_tilt_integrable weights τ
  have i1 : Integrable (fun w : ℝ => 1 + τ * w) (ν : Measure ℝ) :=
    (integrable_const 1).add (iW.const_mul τ)
  have h := integral_mono i1 iA (fun w => by
    have := Real.add_one_le_exp (τ * w); simp only; linarith)
  rw [integral_add (f := fun _ : ℝ => (1 : ℝ)) (g := fun w => τ * w) (integrable_const 1)
    (iW.const_mul τ), integral_const_mul, weights.1] at h
  simp only [integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one, mul_zero,
    add_zero] at h
  exact h

theorem tiltMean_abs_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) {τ : ℝ} (hτ : |τ| * B ≤ 1) :
    |tiltMean ν τ| ≤ 2 * |τ| * B * (B ^ 2 + 1) := by
  have hsupp := weight_support weights
  have iA := exp_tilt_integrable weights τ
  have iW2 := sq_integrable_of_weights weights
  have hM := tiltNorm_ge_one weights τ
  have iW2c : Integrable (fun w : ℝ => w ^ 2 - 1) (ν : Measure ℝ) := iW2.sub (integrable_const 1)
  have iAX : Integrable (fun w : ℝ => Real.exp (τ * w) * (w ^ 2 - 1)) (ν : Measure ℝ) := by
    refine (iA.mul_const (B ^ 2 + 1)).mono' (Continuous.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [hsupp] with w hw
    have hw2 : |w ^ 2 - 1| ≤ B ^ 2 + 1 := by
      have : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hw2 (Real.exp_pos _).le
  have hzero : ∫ w, (w ^ 2 - 1) ∂(ν : Measure ℝ) = 0 := by
    rw [integral_sub iW2 (integrable_const 1), weights.2.1]; simp
  have e : ∫ w, Real.exp (τ * w) * (w ^ 2 - 1) ∂(ν : Measure ℝ) =
      ∫ w, (Real.exp (τ * w) - 1) * (w ^ 2 - 1) ∂(ν : Measure ℝ) := by
    have : (fun w : ℝ => (Real.exp (τ * w) - 1) * (w ^ 2 - 1)) =
        fun w => Real.exp (τ * w) * (w ^ 2 - 1) - (w ^ 2 - 1) := by funext w; ring
    rw [this, integral_sub iAX iW2c, hzero, sub_zero]
  have hnum : |∫ w, Real.exp (τ * w) * (w ^ 2 - 1) ∂(ν : Measure ℝ)| ≤ 2 * |τ| * B * (B ^ 2 + 1) := by
    rw [e]
    have := norm_integral_le_of_norm_le_const (μ := (ν : Measure ℝ))
      (f := fun w : ℝ => (Real.exp (τ * w) - 1) * (w ^ 2 - 1)) (C := 2 * |τ| * B * (B ^ 2 + 1)) (by
        filter_upwards [hsupp] with w hw
        have hw2 : |w ^ 2 - 1| ≤ B ^ 2 + 1 := by
          have : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs w]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg w]
        have hx : |τ * w| ≤ 1 := by
          rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hτ
        have h1 := Real.abs_exp_sub_one_le hx
        have h2 : |τ * w| ≤ |τ| * B := by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
        rw [Real.norm_eq_abs, abs_mul]
        calc |Real.exp (τ * w) - 1| * |w ^ 2 - 1| ≤ (2 * (|τ| * B)) * (B ^ 2 + 1) :=
              mul_le_mul (h1.trans (by linarith)) hw2 (abs_nonneg _) (by positivity)
          _ = _ := by ring)
    simpa [Real.norm_eq_abs, measureReal_univ_eq_one] using this
  unfold tiltMean
  rw [abs_div, abs_of_pos (by linarith : (0:ℝ) < tiltNorm ν τ)]
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ 2 * |τ| * B * (B ^ 2 + 1) := by positivity
  nlinarith

theorem quadMean_abs_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (s : ℝ) (b : Vec n) (hτ : ∀ i, |s * b i| * B ≤ 1) :
    |quadMean ν s b| ≤ 2 * |s| * B * (B ^ 2 + 1) * ∑ i, |b i| ^ 3 := by
  unfold quadMean
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have := tiltMean_abs_le weights hB (hτ i)
  calc b i ^ 2 * |tiltMean ν (s * b i)| ≤ b i ^ 2 * (2 * |s * b i| * B * (B ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left this (sq_nonneg _)
    _ = _ := by rw [abs_mul, ← sq_abs (b i)]; ring

/-- Size of the second-moment half factor. -/
theorem halfW_le (ν : ProbabilityMeasure ℝ) (B s : ℝ) (b : Vec n) {m₄ μb : ℝ} (hm₄ : 0 < m₄)
    (h4 : ∑ i, b i ^ 4 ≤ m₄) (hμ : |quadMean ν s b| ≤ μb) :
    halfW ν B s (1 / (2 * (B ^ 2 + 1) * Real.sqrt m₄)) b ≤
      2 * Real.exp (2 * s ^ 2 * μb + 1 / 2 + 8 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * m₄)) *
        (32 * ((B ^ 2 + 1) ^ 2 * m₄) + 2 * μb ^ 2) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  have hA₂ : 0 < A₂ := by positivity
  set ε := 1 / (2 * (B ^ 2 + 1) * Real.sqrt m₄)
  set m := quadMean ν s b
  set A := A₂ * ∑ i, b i ^ 4
  have hA : 0 ≤ A := by positivity
  have hAm : A ≤ A₂ * m₄ := mul_le_mul_of_nonneg_left h4 hA₂.le
  have hsq : Real.sqrt m₄ ^ 2 = m₄ := Real.sq_sqrt hm₄.le
  have hε2 : ε ^ 2 = 1 / (4 * (A₂ * m₄)) := by
    simp only [ε, A₂]; rw [div_pow, mul_pow, mul_pow, hsq]; ring
  have hεA : ε ^ 2 * A ≤ 1 / 4 := by
    rw [hε2]
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  have h8 : 8 / ε ^ 2 = 32 * (A₂ * m₄) := by rw [hε2]; field_simp; ring
  have hμb : 0 ≤ μb := (abs_nonneg _).trans hμ
  have hm2 : m ^ 2 ≤ μb ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hμ 2
  have hcosh : Real.exp (2 * s ^ 2 * m) + Real.exp (-(2 * s ^ 2 * m)) ≤
      2 * Real.exp (2 * s ^ 2 * μb) := by
    have h1 : 2 * s ^ 2 * m ≤ 2 * s ^ 2 * μb :=
      mul_le_mul_of_nonneg_left ((le_abs_self m).trans hμ) (by positivity)
    have h2 : -(2 * s ^ 2 * m) ≤ 2 * s ^ 2 * μb := by
      have := mul_le_mul_of_nonneg_left ((neg_le_abs m).trans hμ) (by positivity : (0:ℝ) ≤ 2 * s ^ 2)
      linarith
    linarith [Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2]
  have e1 : (ε + 2 * s ^ 2) ^ 2 * A ≤ 1 / 2 + 8 * s ^ 4 * (A₂ * m₄) := by
    have : (ε + 2 * s ^ 2) ^ 2 ≤ 2 * ε ^ 2 + 2 * (2 * s ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (ε - 2 * s ^ 2)]
    have h2 : (2 * s ^ 2) ^ 2 * A ≤ (2 * s ^ 2) ^ 2 * (A₂ * m₄) :=
      mul_le_mul_of_nonneg_left hAm (by positivity)
    calc (ε + 2 * s ^ 2) ^ 2 * A ≤ (2 * ε ^ 2 + 2 * (2 * s ^ 2) ^ 2) * A :=
          mul_le_mul_of_nonneg_right this hA
      _ = 2 * (ε ^ 2 * A) + 2 * ((2 * s ^ 2) ^ 2 * A) := by ring
      _ ≤ 2 * (1 / 4) + 2 * ((2 * s ^ 2) ^ 2 * (A₂ * m₄)) := by linarith
      _ = _ := by ring
  have e2 : (2 * s ^ 2) ^ 2 * A ≤ 1 / 2 + 8 * s ^ 4 * (A₂ * m₄) := by
    have h2 : (2 * s ^ 2) ^ 2 * A ≤ (2 * s ^ 2) ^ 2 * (A₂ * m₄) :=
      mul_le_mul_of_nonneg_left hAm (by positivity)
    have : 0 ≤ s ^ 4 * (A₂ * m₄) := by positivity
    nlinarith
  set G := Real.exp (1 / 2 + 8 * s ^ 4 * (A₂ * m₄))
  have g1 := Real.exp_le_exp.mpr e1
  have g2 := Real.exp_le_exp.mpr e2
  have hW : halfW ν B s ε b = (Real.exp (2 * s ^ 2 * m) + Real.exp (-(2 * s ^ 2 * m))) *
      (8 / ε ^ 2 * Real.exp ((ε + 2 * s ^ 2) ^ 2 * A) +
        2 * m ^ 2 * Real.exp ((2 * s ^ 2) ^ 2 * A)) := rfl
  rw [hW, h8]
  have hin : 32 * (A₂ * m₄) * Real.exp ((ε + 2 * s ^ 2) ^ 2 * A) +
      2 * m ^ 2 * Real.exp ((2 * s ^ 2) ^ 2 * A) ≤ G * (32 * (A₂ * m₄) + 2 * μb ^ 2) := by
    have k1 := mul_le_mul_of_nonneg_left g1 (by positivity : (0:ℝ) ≤ 32 * (A₂ * m₄))
    have k2 : 2 * m ^ 2 * Real.exp ((2 * s ^ 2) ^ 2 * A) ≤ 2 * μb ^ 2 * G :=
      mul_le_mul (by linarith) g2 (Real.exp_pos _).le (by positivity)
    nlinarith
  have hpos : 0 ≤ 32 * (A₂ * m₄) * Real.exp ((ε + 2 * s ^ 2) ^ 2 * A) +
      2 * m ^ 2 * Real.exp ((2 * s ^ 2) ^ 2 * A) := by positivity
  calc _ ≤ 2 * Real.exp (2 * s ^ 2 * μb) * (G * (32 * (A₂ * m₄) + 2 * μb ^ 2)) :=
        mul_le_mul hcosh hin hpos (by positivity)
    _ = _ := by
        have : Real.exp (2 * s ^ 2 * μb + 1 / 2 + 8 * s ^ 4 * (A₂ * m₄)) =
            Real.exp (2 * s ^ 2 * μb) * G := by
          simp only [G]; rw [← Real.exp_add]; congr 1; ring
        rw [this]; ring

/-- Size of the zeroth-moment half factor. -/
theorem halfV_le (ν : ProbabilityMeasure ℝ) (B s : ℝ) (b : Vec n) {m₄ μb : ℝ}
    (h4 : ∑ i, b i ^ 4 ≤ m₄) (hμ : |quadMean ν s b| ≤ μb) :
    halfV ν B s b ≤ 2 * Real.exp (2 * s ^ 2 * μb + 1 / 2 + 8 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * m₄)) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  set m := quadMean ν s b
  have hA : (2 * s ^ 2) ^ 2 * (A₂ * ∑ i, b i ^ 4) ≤ 1 / 2 + 8 * s ^ 4 * (A₂ * m₄) := by
    have h2 : (2 * s ^ 2) ^ 2 * (A₂ * ∑ i, b i ^ 4) ≤ (2 * s ^ 2) ^ 2 * (A₂ * m₄) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4 (by positivity)) (by positivity)
    have : 0 ≤ s ^ 4 * (A₂ * m₄) := by
      have : 0 ≤ ∑ i, b i ^ 4 := sum_nonneg fun i _ => by positivity
      have : 0 ≤ m₄ := this.trans h4
      positivity
    nlinarith
  have h1 : 2 * s ^ 2 * m ≤ 2 * s ^ 2 * μb :=
    mul_le_mul_of_nonneg_left ((le_abs_self m).trans hμ) (by positivity)
  have h2 : -(2 * s ^ 2) * m ≤ 2 * s ^ 2 * μb := by
    have := mul_le_mul_of_nonneg_left ((neg_le_abs m).trans hμ) (by positivity : (0:ℝ) ≤ 2 * s ^ 2)
    linarith
  have hV : halfV ν B s b = Real.exp (2 * s ^ 2 * m + (2 * s ^ 2) ^ 2 * (A₂ * ∑ i, b i ^ 4)) +
      Real.exp (-(2 * s ^ 2) * m + (2 * s ^ 2) ^ 2 * (A₂ * ∑ i, b i ^ 4)) := rfl
  rw [hV]
  have k1 := Real.exp_le_exp.mpr (add_le_add h1 hA)
  have k2 := Real.exp_le_exp.mpr (add_le_add h2 hA)
  have e : 2 * s ^ 2 * μb + (1 / 2 + 8 * s ^ 4 * (A₂ * m₄)) =
      2 * s ^ 2 * μb + 1 / 2 + 8 * s ^ 4 * (A₂ * m₄) := by ring
  rw [e] at k1 k2
  linarith

/-- **Two halves.** A unit vector with entries `aᵢ² ≤ 1/4` splits into two halves of mass at
least `1/4` each. -/
theorem exists_halves (a : Vec n) (hS : ∑ i, a i ^ 2 = 1) (hM : ∀ i, a i ^ 2 ≤ 1 / 4) :
    ∃ I : Finset (Fin n), 1 / 4 ≤ ∑ i, restrictVec I a i ^ 2 ∧
      1 / 4 ≤ ∑ i, restrictVec Iᶜ a i ^ 2 := by
  have hr : ∀ T : Finset (Fin n), ∑ i, restrictVec T a i ^ 2 = ∑ i ∈ T, a i ^ 2 := fun T => by
    unfold restrictVec
    rw [← sum_filter_add_sum_filter_not univ (· ∈ T)]
    have h1 : ∑ i ∈ univ.filter (· ∈ T), (if i ∈ T then a i else 0) ^ 2 = ∑ i ∈ T, a i ^ 2 := by
      rw [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun i hi => by rw [if_pos hi]
    have h2 : ∑ i ∈ univ.filter (fun i => i ∉ T), (if i ∈ T then a i else 0) ^ 2 = 0 :=
      sum_eq_zero fun i hi => by rw [if_neg (mem_filter.mp hi).2]; ring
    rw [h1, h2, add_zero]
  have key : ∀ T : Finset (Fin n), 1 / 4 ≤ ∑ i ∈ T, a i ^ 2 →
      ∃ I ⊆ T, 1 / 4 ≤ ∑ i ∈ I, a i ^ 2 ∧ ∑ i ∈ I, a i ^ 2 ≤ 1 / 2 := by
    intro T
    induction T using Finset.strongInduction with
    | H T ih =>
      intro hT
      by_cases h : ∑ i ∈ T, a i ^ 2 ≤ 1 / 2
      · exact ⟨T, subset_refl _, hT, h⟩
      · push_neg at h
        have hne : T.Nonempty := by
          by_contra h0
          rw [not_nonempty_iff_eq_empty] at h0
          rw [h0, sum_empty] at h; linarith
        obtain ⟨i, hi⟩ := hne
        have hsub : T.erase i ⊂ T := erase_ssubset hi
        have hsum : ∑ j ∈ T.erase i, a j ^ 2 = ∑ j ∈ T, a j ^ 2 - a i ^ 2 := by
          rw [← sum_erase_add T _ hi]; ring
        obtain ⟨I, hI, h1, h2⟩ := ih _ hsub (by rw [hsum]; linarith [hM i])
        exact ⟨I, hI.trans (erase_subset _ _), h1, h2⟩
  obtain ⟨I, _, h1, h2⟩ := key univ (by rw [hS]; norm_num)
  refine ⟨I, by rw [hr]; exact h1, ?_⟩
  rw [hr]
  have := sum_compl_add_sum I (fun i => a i ^ 2)
  linarith

/-- **Per-column strip at explicit sizes.** For a unit column with `aᵢ² ≤ M ≤ 1/4`,
`Σaᵢ⁴ ≤ m₄`, `Σ|aᵢ|³ ≤ m₃`, with `μ̄ = 2sB(B²+1)m₃` and `A₂ = (B²+1)²`:
`P(strip) ≤ 4e^{-1/(16A₂M)} + 4e^{-s²/2} e^{s³B³m₃ + 2s²μ̄ + 8s⁴A₂m₄ + 1}
  (2s/√(c/2) (32A₂m₄ + 2μ̄²) + e^{-cΞ²/4})`. -/
theorem colStrip_rate (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (a : Vec n) {s c u₁ T₀ Ξ M m₃ m₄ : ℝ} (hs : 0 < s) (hc : 0 < c) (hu₁ : 0 < u₁)
    (hΞ : 0 ≤ Ξ) (hm₄ : 0 < m₄)
    (hS : ∑ i, a i ^ 2 = 1) (hMa : ∀ i, a i ^ 2 ≤ M) (hM4 : M ≤ 1 / 4)
    (h4 : ∑ i, a i ^ 4 ≤ m₄) (hM : 0 < M) (h3 : ∑ i, |a i| ^ 3 ≤ m₃)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθ : ∀ i, |s * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (hτB : ∀ i, |s * a i| * B ≤ 1) (hsM : 2 * s ^ 2 * M * (B ^ 2 + 1) ≤ 1 / 2) :
    (sample ν n).real (colStrip a s) ≤
      4 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * M)))) +
      4 * Real.exp (-(s ^ 2 / 2)) *
        Real.exp (s ^ 3 * B ^ 3 * m₃ + 2 * s ^ 2 * (2 * s * B * (B ^ 2 + 1) * m₃) +
          8 * s ^ 4 * ((B ^ 2 + 1) ^ 2 * m₄) + 1) *
        (2 * s / Real.sqrt (c / 2) * (32 * ((B ^ 2 + 1) ^ 2 * m₄) +
            2 * (2 * s * B * (B ^ 2 + 1) * m₃) ^ 2) +
          Real.exp (-(c * Ξ ^ 2 / 4))) := by
  set A₂ := (B ^ 2 + 1) ^ 2
  set μb := 2 * s * B * (B ^ 2 + 1) * m₃
  have hm₃ : 0 ≤ m₃ := (sum_nonneg fun i _ => by positivity).trans h3
  have hμb : 0 ≤ μb := by positivity
  obtain ⟨I, hSI, hSJ⟩ := exists_halves a hS (fun i => (hMa i).trans hM4)
  set aI := restrictVec I a
  set aJ := restrictVec Iᶜ a
  set ε := 1 / (2 * (B ^ 2 + 1) * Real.sqrt m₄)
  have hε : 0 < ε := by positivity
  have h4M : ∑ i, a i ^ 4 ≤ M := by
    calc ∑ i, a i ^ 4 = ∑ i, a i ^ 2 * a i ^ 2 := sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i, M * a i ^ 2 := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hMa i) (sq_nonneg _)
      _ = M := by rw [← mul_sum, hS, mul_one]
  have hrow : ∀ i, (ε + 2 * s ^ 2) * a i ^ 2 * (B ^ 2 + 1) ≤ 1 := fun i => by
    have ha4 : a i ^ 4 ≤ m₄ := (single_le_sum (fun j _ => by positivity) (mem_univ i)).trans h4
    have ha2 : a i ^ 2 ≤ Real.sqrt m₄ := by
      rw [show a i ^ 2 = Real.sqrt (a i ^ 4) by
        rw [show a i ^ 4 = (a i ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]]
      exact Real.sqrt_le_sqrt ha4
    have hsq : 0 < Real.sqrt m₄ := Real.sqrt_pos.mpr hm₄
    have e1 : ε * a i ^ 2 * (B ^ 2 + 1) ≤ 1 / 2 := by
      simp only [ε]
      rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg B]
    have e2 : 2 * s ^ 2 * a i ^ 2 * (B ^ 2 + 1) ≤ 1 / 2 :=
      le_trans (by gcongr; exact hMa i) hsM
    nlinarith
  have F := colStrip_fubini ν weights hB a I hs hε hc hu₁ hM (by linarith) (by linarith) hdampT hθ
    ha hΞ hrow hMa h4M
  -- sizes
  have absI : ∀ i, |aI i| ≤ |a i| := fun i => by
    simp only [aI, restrictVec]; split_ifs <;> simp
  have absJ : ∀ i, |aJ i| ≤ |a i| := fun i => by
    simp only [aJ, restrictVec]; split_ifs <;> simp
  have cubeI : ∑ i, |aI i| ^ 3 ≤ m₃ :=
    (sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (absI i) 3).trans h3
  have cubeJ : ∑ i, |aJ i| ^ 3 ≤ m₃ :=
    (sum_le_sum fun i _ => pow_le_pow_left₀ (abs_nonneg _) (absJ i) 3).trans h3
  have quartI : ∑ i, aI i ^ 4 ≤ m₄ := (restrictVec_quart_le I a).trans h4
  have quartJ : ∑ i, aJ i ^ 4 ≤ m₄ := (restrictVec_quart_le Iᶜ a).trans h4
  have τI : ∀ i, |s * aI i| * B ≤ 1 := fun i => le_trans (by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absI i) (abs_nonneg _)) hB)
    (hτB i)
  have τJ : ∀ i, |s * aJ i| * B ≤ 1 := fun i => le_trans (by
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (absJ i) (abs_nonneg _)) hB)
    (hτB i)
  have μI : |quadMean ν s aI| ≤ μb := by
    refine (quadMean_abs_le weights hB s aI τI).trans ?_
    rw [abs_of_pos hs]; simp only [μb]; gcongr
  have μJ : |quadMean ν s aJ| ≤ μb := by
    refine (quadMean_abs_le weights hB s aJ τJ).trans ?_
    rw [abs_of_pos hs]; simp only [μb]; gcongr
  set G := Real.exp (2 * s ^ 2 * μb + 1 / 2 + 8 * s ^ 4 * (A₂ * m₄))
  set K := 32 * (A₂ * m₄) + 2 * μb ^ 2
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hK : 0 ≤ K := by positivity
  have WI : halfW ν B s ε aI ≤ 2 * G * K := halfW_le ν B s aI hm₄ quartI μI
  have WJ : halfW ν B s ε aJ ≤ 2 * G * K := halfW_le ν B s aJ hm₄ quartJ μJ
  have VI : halfV ν B s aI ≤ 2 * G := halfV_le ν B s aI quartI μI
  have VJ : halfV ν B s aJ ≤ 2 * G := halfV_le ν B s aJ quartJ μJ
  set X := 2 * s / Real.sqrt (c / 2)
  set ρ := Real.exp (-(c * Ξ ^ 2 / 4))
  have hX : 0 ≤ X := by positivity
  have hρ : 0 ≤ ρ := (Real.exp_pos _).le
  have XJ : 2 * s / Real.sqrt (2 * (c * ∑ i, aJ i ^ 2)) ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left hSJ hc.le
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (by linarith)
  have XI : 2 * s / Real.sqrt (2 * (c * ∑ i, aI i ^ 2)) ≤ X := by
    have h1 := mul_le_mul_of_nonneg_left hSI hc.le
    apply div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by positivity))
    exact Real.sqrt_le_sqrt (by linarith)
  have ρJ : Real.exp (-(c * Ξ ^ 2 * ∑ i, aJ i ^ 2)) ≤ ρ := by
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ c * Ξ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hSJ h0
    linarith
  have ρI : Real.exp (-(c * Ξ ^ 2 * ∑ i, aI i ^ 2)) ≤ ρ := by
    apply Real.exp_le_exp.mpr
    have h0 : 0 ≤ c * Ξ ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hSI h0
    linarith
  have nWI := halfW_nonneg ν B s ε aI
  have nWJ := halfW_nonneg ν B s ε aJ
  have nVI := halfV_nonneg ν B s aI
  have nVJ := halfV_nonneg ν B s aJ
  have t1 := mul_le_mul XJ WI nWI hX
  have t2 := mul_le_mul ρJ VI nVI hρ
  have t3 := mul_le_mul XI WJ nWJ hX
  have t4 := mul_le_mul ρI VJ nVJ hρ
  have hbr : 2 * s / Real.sqrt (2 * (c * ∑ i, aJ i ^ 2)) * halfW ν B s ε aI +
      Real.exp (-(c * Ξ ^ 2 * ∑ i, aJ i ^ 2)) * halfV ν B s aI +
      (2 * s / Real.sqrt (2 * (c * ∑ i, aI i ^ 2)) * halfW ν B s ε aJ +
        Real.exp (-(c * Ξ ^ 2 * ∑ i, aI i ^ 2)) * halfV ν B s aJ) ≤ 4 * G * (X * K + ρ) := by
    have e : X * (2 * G * K) + ρ * (2 * G) + (X * (2 * G * K) + ρ * (2 * G)) =
        4 * G * (X * K + ρ) := by ring
    linarith
  have hZ := tiltNorm_prod_le weights hB s a hτB
  rw [hS, abs_of_pos hs] at hZ
  have hZ' : ∏ i, tiltNorm ν (s * a i) ≤ Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * m₃) :=
    hZ.trans (Real.exp_le_exp.mpr (by
      have : s ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3 ≤ s ^ 3 * B ^ 3 * m₃ :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
      linarith))
  have hZp : 0 ≤ ∏ i, tiltNorm ν (s * a i) := (tiltNorm_prod_pos ν weights s a).le
  have hbrn : 0 ≤ 2 * s / Real.sqrt (2 * (c * ∑ i, aJ i ^ 2)) * halfW ν B s ε aI +
      Real.exp (-(c * Ξ ^ 2 * ∑ i, aJ i ^ 2)) * halfV ν B s aI +
      (2 * s / Real.sqrt (2 * (c * ∑ i, aI i ^ 2)) * halfW ν B s ε aJ +
        Real.exp (-(c * Ξ ^ 2 * ∑ i, aI i ^ 2)) * halfV ν B s aJ) :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) nWI) (mul_nonneg (Real.exp_pos _).le nVI))
      (add_nonneg (mul_nonneg (by positivity) nWJ) (mul_nonneg (Real.exp_pos _).le nVJ))
  have hpre : Real.exp (-s ^ 2) * (∏ i, tiltNorm ν (s * a i)) * Real.exp (1 / 2) ≤
      Real.exp (-s ^ 2) * Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * m₃) * Real.exp (1 / 2) := by
    gcongr
  have hmain := mul_le_mul hpre hbr hbrn
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) (Real.exp_pos _).le)
  have eq : Real.exp (-s ^ 2) * Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * m₃) * Real.exp (1 / 2) *
      (4 * G * (X * K + ρ)) = 4 * Real.exp (-(s ^ 2 / 2)) *
        Real.exp (s ^ 3 * B ^ 3 * m₃ + 2 * s ^ 2 * μb + 8 * s ^ 4 * (A₂ * m₄) + 1) *
        (X * K + ρ) := by
    have : Real.exp (-s ^ 2) * Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * m₃) * Real.exp (1 / 2) * G =
        Real.exp (-(s ^ 2 / 2)) *
          Real.exp (s ^ 3 * B ^ 3 * m₃ + 2 * s ^ 2 * μb + 8 * s ^ 4 * (A₂ * m₄) + 1) := by
      simp only [G]
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
    calc _ = 4 * (Real.exp (-s ^ 2) * Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * m₃) *
          Real.exp (1 / 2) * G) * (X * K + ρ) := by ring
      _ = _ := by rw [this]; ring
  rw [eq] at hmain
  refine F.trans ?_
  have e2 : Real.exp (-s ^ 2) * (∏ i, tiltNorm ν (s * a i)) * Real.exp (1 / 2) *
      (2 * s / Real.sqrt (2 * (c * ∑ i, aJ i ^ 2)) * halfW ν B s ε aI +
        Real.exp (-(c * Ξ ^ 2 * ∑ i, aJ i ^ 2)) * halfV ν B s aI +
        (2 * s / Real.sqrt (2 * (c * ∑ i, aI i ^ 2)) * halfW ν B s ε aJ +
          Real.exp (-(c * Ξ ^ 2 * ∑ i, aI i ^ 2)) * halfV ν B s aJ)) ≤
      4 * Real.exp (-(s ^ 2 / 2)) *
        Real.exp (s ^ 3 * B ^ 3 * m₃ + 2 * s ^ 2 * μb + 8 * s ^ 4 * (A₂ * m₄) + 1) *
        (X * K + ρ) := hmain
  linarith [e2]

end Section811
end OrdinaryWildThreeHalves
