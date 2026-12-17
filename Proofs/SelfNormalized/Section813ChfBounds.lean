/-
  Characteristic-function bounds for the scalar concentration of §8.13.1.
  * `exp_I_taylor`: `‖e^{iu} - (1 + iu - u²/2)‖ ≤ (2/9)|u|³` for `|u| ≤ 1`.
  * `chf_small`: a law bounded by `B` with variance `σ² ≥ σ₀²` has
    `‖φ(s)‖ ≤ 1 - σ₀² s²/4` for `|s| ≤ 1/(4B)`.
  * `chf_tilted_close`: a bounded tilt moves `φ` by at most `2e^{2L} E|g|`, uniformly in `s`.
  * `chf_map_close`: changing a variable on a set of mass `ε` moves `φ` by at most `2ε`.
-/
import SelfNormalized.Section813ScalarConc

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

theorem exp_I_taylor {u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.exp (↑u * Complex.I) - (1 + ↑u * Complex.I - ((u ^ 2 / 2 : ℝ) : ℂ))‖ ≤ 2 / 9 * |u| ^ 3 := by
  have hx : ‖(↑u * Complex.I : ℂ)‖ = |u| := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have h := Complex.exp_bound (x := ↑u * Complex.I) (by rw [hx]; exact hu) (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, (↑u * Complex.I) ^ m / (m.factorial : ℂ) =
      1 + ↑u * Complex.I - ((u ^ 2 / 2 : ℝ) : ℂ) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add, Nat.succ_eq_add_one, Nat.cast_mul, Nat.cast_ofNat]
    push_cast
    rw [mul_pow, Complex.I_sq]; ring
  rw [hs, hx] at h
  refine h.trans (le_of_eq ?_)
  norm_num [Nat.factorial]; ring

theorem integrable_of_ae_bound {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → ℂ}
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hb : ∀ᵐ y ∂μ, ‖f y‖ ≤ C) : Integrable f μ :=
  Integrable.mono' (integrable_const C) hf hb

/-- **Small-frequency bound.** -/
theorem chf_small (μ : Measure ℝ) [IsProbabilityMeasure μ] {B σ₀ : ℝ} (hB : 0 < B)
    (hb : ∀ᵐ y ∂μ, |y| ≤ B) (hσ : σ₀ ^ 2 ≤ ∫ y, (y - ∫ z, z ∂μ) ^ 2 ∂μ) {s : ℝ}
    (hs : |s| ≤ 1 / (4 * B)) : ‖chf μ s‖ ≤ 1 - σ₀ ^ 2 * s ^ 2 / 4 := by
  set m₁ := ∫ z, z ∂μ
  set σ2 := ∫ y, (y - m₁) ^ 2 ∂μ
  have hyint : Integrable (fun y : ℝ => y) μ :=
    Integrable.mono' (integrable_const B) measurable_id.aestronglyMeasurable
      (hb.mono fun y h => by rwa [Real.norm_eq_abs])
  have hm₁ : |m₁| ≤ B := by
    calc |m₁| ≤ ∫ y, |y| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _y, B ∂μ := integral_mono_ae hyint.abs (integrable_const B) hb
      _ = B := by simp
  have hZ : ∀ᵐ y ∂μ, |y - m₁| ≤ 2 * B := hb.mono fun y h => by
    calc |y - m₁| ≤ |y| + |m₁| := abs_sub _ _
      _ ≤ 2 * B := by linarith
  have hZ2int : Integrable (fun y => (y - m₁) ^ 2) μ :=
    Integrable.mono' (integrable_const ((2 * B) ^ 2))
      ((measurable_id.sub_const _).pow_const 2).aestronglyMeasurable
      (hZ.mono fun y h => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have := abs_le.mp h; nlinarith)
  have hσ2 : σ2 ≤ 4 * B ^ 2 := by
    calc σ2 ≤ ∫ _y, (2 * B) ^ 2 ∂μ := integral_mono_ae hZ2int (integrable_const _)
          (hZ.mono fun y h => by have := abs_le.mp h; simp only; nlinarith)
      _ = 4 * B ^ 2 := by simp; ring
  have hσ20 : 0 ≤ σ2 := integral_nonneg fun y => sq_nonneg _
  have hsB : |s| * B ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hs hB.le
    rwa [show 1 / (4 * B) * B = 1 / 4 by field_simp; ring] at this
  -- factor the mean
  have hfac : chf μ s = Complex.exp (↑(s * m₁) * Complex.I) *
      ∫ y, Complex.exp (↑(s * (y - m₁)) * Complex.I) ∂μ := by
    unfold chf
    rw [← MeasureTheory.integral_const_mul]
    congr 1; funext y
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  -- Taylor remainder
  set R : ℝ → ℂ := fun y => Complex.exp (↑(s * (y - m₁)) * Complex.I) -
    (1 + ↑(s * (y - m₁)) * Complex.I - (((s * (y - m₁)) ^ 2 / 2 : ℝ) : ℂ))
  have hRb : ∀ᵐ y ∂μ, ‖R y‖ ≤ 2 / 9 * |s| ^ 3 * (2 * B) * (y - m₁) ^ 2 := by
    filter_upwards [hZ] with y hy
    have hu : |s * (y - m₁)| ≤ 1 := by
      rw [abs_mul]
      calc |s| * |y - m₁| ≤ |s| * (2 * B) := mul_le_mul_of_nonneg_left hy (abs_nonneg _)
        _ ≤ 1 := by linarith
    refine (exp_I_taylor hu).trans ?_
    rw [abs_mul, mul_pow]
    have h3 : |y - m₁| ^ 3 ≤ (2 * B) * (y - m₁) ^ 2 := by
      rw [pow_succ, ← sq_abs (y - m₁)]
      have : 0 ≤ |y - m₁| ^ 2 := sq_nonneg _
      nlinarith
    have : 0 ≤ 2 / 9 * |s| ^ 3 := by positivity
    calc 2 / 9 * (|s| ^ 3 * |y - m₁| ^ 3) = 2 / 9 * |s| ^ 3 * |y - m₁| ^ 3 := by ring
      _ ≤ 2 / 9 * |s| ^ 3 * ((2 * B) * (y - m₁) ^ 2) := mul_le_mul_of_nonneg_left h3 this
      _ = _ := by ring
  have hcm : Continuous fun y : ℝ => Complex.exp (↑(s * (y - m₁)) * Complex.I) := by fun_prop
  have hEint : Integrable (fun y => Complex.exp (↑(s * (y - m₁)) * Complex.I)) μ :=
    integrable_of_ae_bound hcm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (Complex.norm_exp_ofReal_mul_I _).le)
  have hlin0 : Integrable (fun y => (↑(s * (y - m₁)) : ℂ) * Complex.I) μ :=
    (((hyint.sub (integrable_const m₁)).const_mul s).ofReal).mul_const Complex.I
  have hlin : Integrable (fun y => (1 : ℂ) + ↑(s * (y - m₁)) * Complex.I) μ :=
    (integrable_const 1).add hlin0
  have hquad : Integrable (fun y => (((s * (y - m₁)) ^ 2 / 2 : ℝ) : ℂ)) μ := by
    have : Integrable (fun y => (s * (y - m₁)) ^ 2 / 2) μ := by
      have := (hZ2int.const_mul (s ^ 2)).div_const 2
      refine this.congr (Filter.Eventually.of_forall fun y => ?_); simp only; ring
    exact this.ofReal
  have hRint : Integrable R μ := hEint.sub (hlin.sub hquad)
  have hsplit : (∫ y, Complex.exp (↑(s * (y - m₁)) * Complex.I) ∂μ) =
      ((1 - s ^ 2 * σ2 / 2 : ℝ) : ℂ) + ∫ y, R y ∂μ := by
    have e1 : (∫ y, R y ∂μ) = (∫ y, Complex.exp (↑(s * (y - m₁)) * Complex.I) ∂μ) -
        ((∫ y, ((1 : ℂ) + ↑(s * (y - m₁)) * Complex.I) ∂μ) -
          ∫ y, (((s * (y - m₁)) ^ 2 / 2 : ℝ) : ℂ) ∂μ) := by
      have h1 := integral_sub hEint (hlin.sub hquad)
      have h2 := integral_sub hlin hquad
      exact h1.trans (by rw [← h2]; rfl)
    have e2 : (∫ y, ((1 : ℂ) + ↑(s * (y - m₁)) * Complex.I) ∂μ) = 1 := by
      rw [integral_add (f := fun _ => (1 : ℂ)) (g := fun y => (↑(s * (y - m₁)) : ℂ) * Complex.I)
        (integrable_const 1) hlin0,
        MeasureTheory.integral_mul_const, integral_complex_ofReal]
      have : ∫ y, s * (y - m₁) ∂μ = 0 := by
        rw [MeasureTheory.integral_const_mul, integral_sub hyint (integrable_const m₁)]
        simp [m₁]
      rw [this]; simp
    have e3 : (∫ y, (((s * (y - m₁)) ^ 2 / 2 : ℝ) : ℂ) ∂μ) = ((s ^ 2 * σ2 / 2 : ℝ) : ℂ) := by
      rw [integral_complex_ofReal]; congr 1
      rw [show (fun y => (s * (y - m₁)) ^ 2 / 2) = fun y => s ^ 2 / 2 * (y - m₁) ^ 2 by
        funext y; ring, MeasureTheory.integral_const_mul]
      ring
    rw [e1, e2, e3]; push_cast; ring
  rw [hsplit]
  have hRn : ‖∫ y, R y ∂μ‖ ≤ 2 / 9 * |s| ^ 3 * (2 * B) * σ2 := by
    calc ‖∫ y, R y ∂μ‖ ≤ ∫ y, ‖R y‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, 2 / 9 * |s| ^ 3 * (2 * B) * (y - m₁) ^ 2 ∂μ :=
          integral_mono_ae hRint.norm (hZ2int.const_mul _) hRb
      _ = _ := by rw [MeasureTheory.integral_const_mul]
  have hs2 : s ^ 2 * σ2 ≤ 1 / 4 := by
    have h1 : s ^ 2 ≤ 1 / (16 * B ^ 2) := by
      rw [← sq_abs]
      calc |s| ^ 2 ≤ (1 / (4 * B)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hs 2
        _ = 1 / (16 * B ^ 2) := by field_simp; ring
    calc s ^ 2 * σ2 ≤ 1 / (16 * B ^ 2) * (4 * B ^ 2) :=
          mul_le_mul h1 hσ2 hσ20 (by positivity)
      _ = 1 / 4 := by field_simp; ring
  have hpos : 0 ≤ 1 - s ^ 2 * σ2 / 2 := by nlinarith
  calc ‖((1 - s ^ 2 * σ2 / 2 : ℝ) : ℂ) + ∫ y, R y ∂μ‖
      ≤ ‖((1 - s ^ 2 * σ2 / 2 : ℝ) : ℂ)‖ + ‖∫ y, R y ∂μ‖ := norm_add_le _ _
    _ ≤ (1 - s ^ 2 * σ2 / 2) + 2 / 9 * |s| ^ 3 * (2 * B) * σ2 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]; linarith
    _ ≤ 1 - σ2 * s ^ 2 / 4 := by
        have h3 : |s| ^ 3 * B = s ^ 2 * (|s| * B) := by rw [pow_succ, sq_abs]; ring
        have : 2 / 9 * |s| ^ 3 * (2 * B) * σ2 = 4 / 9 * (s ^ 2 * σ2) * (|s| * B) := by
          rw [show 2 / 9 * |s| ^ 3 * (2 * B) * σ2 = 4 / 9 * (|s| ^ 3 * B) * σ2 by ring, h3]; ring
        rw [this]
        have hq : 0 ≤ s ^ 2 * σ2 := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hsB hq]
    _ ≤ 1 - σ₀ ^ 2 * s ^ 2 / 4 := by nlinarith [sq_nonneg s]

theorem integrable_of_ae_bound' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {s : ℝ}
    (hf : AEStronglyMeasurable (fun x => Complex.exp (↑(s * f x) * Complex.I)) μ) :
    Integrable (fun x => Complex.exp (↑(s * f x) * Complex.I)) μ :=
  Integrable.mono' (integrable_const 1) hf
    (Filter.Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)

theorem abs_exp_sub_one_le_mul (x : ℝ) : |exp x - 1| ≤ exp |x| * |x| := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, abs_of_nonneg (by linarith [add_one_le_exp x])]
    have h := add_one_le_exp (-x)
    have he : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    nlinarith [exp_pos x]
  · rw [abs_of_nonpos hx, abs_of_nonpos (by linarith [exp_le_one_iff.mpr hx])]
    have h := add_one_le_exp x
    have : 1 ≤ exp (-x) := one_le_exp_iff.mpr (by linarith)
    nlinarith

/-- **Cramér transfer through a bounded tilt.** -/
theorem chf_tilted_close {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {g : α → ℝ} (gm : Measurable g) {L : ℝ} (hg : ∀ x, |g x| ≤ L) {Y : α → ℝ} (Ym : Measurable Y)
    (s : ℝ) :
    ‖(∫ x, Complex.exp (↑(s * Y x) * Complex.I) ∂μ.tilted g) -
        ∫ x, Complex.exp (↑(s * Y x) * Complex.I) ∂μ‖ ≤ 2 * exp (2 * L) * ∫ x, |g x| ∂μ := by
  have hexpb : ∀ x, exp (g x) ≤ exp L := fun x => exp_le_exp.mpr ((le_abs_self _).trans (hg x))
  have hei : Integrable (fun x => exp (g x)) μ :=
    Integrable.mono' (integrable_const (exp L)) gm.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hexpb x)
  have hgi : Integrable (fun x => |g x|) μ :=
    Integrable.mono' (integrable_const L) gm.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hg x)
  set Z := ∫ x, exp (g x) ∂μ
  have hZ : exp (-L) ≤ Z := by
    have : ∫ _x, exp (-L) ∂μ ≤ Z := integral_mono (integrable_const _) hei
      fun x => exp_le_exp.mpr (by have := abs_le.mp (hg x); linarith)
    simpa using this
  have hZ0 : 0 < Z := (exp_pos _).trans_le hZ
  have hF : Continuous fun y : ℝ => Complex.exp (↑(s * y) * Complex.I) := by fun_prop
  have hFi : Integrable (fun x => Complex.exp (↑(s * Y x) * Complex.I)) μ :=
    integrable_of_ae_bound' (hF.measurable.comp Ym).aestronglyMeasurable
  rw [integral_tilted]
  have hdi : Integrable (fun x => ((exp (g x) / Z) : ℝ) • Complex.exp (↑(s * Y x) * Complex.I)) μ := by
    refine Integrable.mono' ((hei.div_const Z)) ?_ (Filter.Eventually.of_forall fun x => ?_)
    · exact ((gm.exp.div_const Z).aestronglyMeasurable).smul (hF.measurable.comp Ym).aestronglyMeasurable
    · rw [norm_smul, Complex.norm_exp_ofReal_mul_I, mul_one, Real.norm_eq_abs,
        abs_of_pos (div_pos (exp_pos _) hZ0)]
  rw [← integral_sub hdi hFi]
  have hpt : ∀ x, ‖((exp (g x) / Z) : ℝ) • Complex.exp (↑(s * Y x) * Complex.I) -
      Complex.exp (↑(s * Y x) * Complex.I)‖ ≤ |exp (g x) / Z - 1| := by
    intro x
    rw [show ((exp (g x) / Z) : ℝ) • Complex.exp (↑(s * Y x) * Complex.I) -
        Complex.exp (↑(s * Y x) * Complex.I) =
        ((exp (g x) / Z - 1 : ℝ) : ℂ) * Complex.exp (↑(s * Y x) * Complex.I) by
      rw [Complex.real_smul]; push_cast; ring]
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hdev : ∀ x, |exp (g x) / Z - 1| ≤ exp L * (|exp (g x) - 1| + |1 - Z|) := by
    intro x
    rw [show exp (g x) / Z - 1 = ((exp (g x) - 1) + (1 - Z)) / Z by field_simp, abs_div,
      abs_of_pos hZ0, div_le_iff₀ hZ0]
    have h1 := abs_add (exp (g x) - 1) (1 - Z)
    have h2 : 1 ≤ exp L * Z := by
      calc (1:ℝ) = exp L * exp (-L) := by rw [← exp_add]; simp
        _ ≤ exp L * Z := mul_le_mul_of_nonneg_left hZ (exp_pos _).le
    have h3 : 0 ≤ |exp (g x) - 1| + |1 - Z| := by positivity
    nlinarith
  have h1Z : |1 - Z| ≤ exp L * ∫ x, |g x| ∂μ := by
    have : 1 - Z = ∫ x, (1 - exp (g x)) ∂μ := by
      rw [integral_sub (integrable_const 1) hei]; simp [Z]
    rw [this]
    calc |∫ x, (1 - exp (g x)) ∂μ| ≤ ∫ x, |1 - exp (g x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, exp L * |g x| ∂μ := by
          refine integral_mono ((integrable_const 1).sub hei).abs (hgi.const_mul _) fun x => ?_
          rw [abs_sub_comm]
          calc |exp (g x) - 1| ≤ exp |g x| * |g x| := abs_exp_sub_one_le_mul _
            _ ≤ exp L * |g x| := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hg x)) (abs_nonneg _)
      _ = _ := MeasureTheory.integral_const_mul _ _
  have hmaj : ∀ x, ‖((exp (g x) / Z) : ℝ) • Complex.exp (↑(s * Y x) * Complex.I) -
      Complex.exp (↑(s * Y x) * Complex.I)‖ ≤
        exp L * (exp L * |g x| + exp L * ∫ y, |g y| ∂μ) := by
    intro x
    refine (hpt x).trans ((hdev x).trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le))
    have := (abs_exp_sub_one_le_mul (g x)).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hg x)) (abs_nonneg _))
    linarith
  calc ‖∫ x, (((exp (g x) / Z) : ℝ) • Complex.exp (↑(s * Y x) * Complex.I) -
        Complex.exp (↑(s * Y x) * Complex.I)) ∂μ‖
      ≤ ∫ x, exp L * (exp L * |g x| + exp L * ∫ y, |g y| ∂μ) ∂μ :=
        norm_integral_le_of_norm_le ((hgi.const_mul _).add (integrable_const _) |>.const_mul _)
          (Filter.Eventually.of_forall hmaj)
    _ = 2 * exp (2 * L) * ∫ x, |g x| ∂μ := by
        rw [MeasureTheory.integral_const_mul, integral_add (hgi.const_mul _) (integrable_const _),
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const, measureReal_univ_eq_one,
          one_smul, show 2 * L = L + L by ring, exp_add]
        ring

/-- **Changing the variable on a small set.** -/
theorem chf_map_close {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {Y Y' : α → ℝ} (Ym : Measurable Y) (Ym' : Measurable Y') (s : ℝ) :
    ‖(∫ x, Complex.exp (↑(s * Y x) * Complex.I) ∂μ) -
        ∫ x, Complex.exp (↑(s * Y' x) * Complex.I) ∂μ‖ ≤ 2 * μ.real {x | Y x ≠ Y' x} := by
  have hF : Continuous fun y : ℝ => Complex.exp (↑(s * y) * Complex.I) := by fun_prop
  have hFi := integrable_of_ae_bound' (μ := μ) (hF.measurable.comp Ym).aestronglyMeasurable
  have hFi' := integrable_of_ae_bound' (μ := μ) (hF.measurable.comp Ym').aestronglyMeasurable
  have hS : MeasurableSet {x | Y x ≠ Y' x} := (measurableSet_eq_fun Ym Ym').compl
  rw [← integral_sub hFi hFi']
  calc ‖∫ x, (Complex.exp (↑(s * Y x) * Complex.I) - Complex.exp (↑(s * Y' x) * Complex.I)) ∂μ‖
      ≤ ∫ x, ({x | Y x ≠ Y' x} : Set α).indicator (fun _ => (2:ℝ)) x ∂μ := by
        refine norm_integral_le_of_norm_le ((integrable_const _).indicator hS)
          (Filter.Eventually.of_forall fun x => ?_)
        by_cases hx : Y x ≠ Y' x
        · rw [Set.indicator_of_mem hx]
          calc _ ≤ ‖Complex.exp (↑(s * Y x) * Complex.I)‖ +
                ‖Complex.exp (↑(s * Y' x) * Complex.I)‖ := norm_sub_le _ _
            _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I]; norm_num
        · rw [Set.indicator_of_not_mem hx]; push_neg at hx; rw [hx, sub_self, norm_zero]
    _ = 2 * μ.real {x | Y x ≠ Y' x} := by
        rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]

end Section813
end OrdinaryWildThreeHalves
