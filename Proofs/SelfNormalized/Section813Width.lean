/-
  §8.13, Lemma 8.13.1 completed for the (W2) widths, and the gate of Step 3.

  Proved here, with no `sorry`. Every final constant depends only on `M`, `K`, the weights, the
  second-moment bound `S₂ ≥ E_P f_k²` and `G ≥ E_P g_j`; sup bounds are used only for integrability.
  * `cut_tail`, `cut_tail_sq`: `|x − U(x)| ≤ x⁴/τ³`, `(x − U(x))² ≤ x⁴/τ²` for `U = cut τ`;
  * `cs_abs_integral`, `tilt_mean_expansion_sm`: drift of a bounded tilt with a Cauchy–Schwarz
    remainder `a² √E(f−m)² √E v⁴`;
  * `truncated_covariance_average_sm`: the truncated spectral bound
    `p⁻¹ Σ_l (E[(f − m) U_l])² ≤ 2K S/p + 2 S M/τ²`, `S = E(f − m)²`;
  * `tilted_half_square_core`: a half-average under a row tilt is fluctuation plus squared drift;
  * `witness_averaged_half_square`: (W9) averaged over the crossing coordinate `l`;
  * `witness_averaged_W2_rate`: the (W2) width has witness-averaged tilted expectation at most
    `(Wt e² S₂ (2 + 216eK + 12M) + Wt' e² G) · D²/n` (needs `L ≤ τ²`, `L² ≤ n`, `L = 1 + log p`);
  * `W2_expected`, `gate_fail_W2`, `gate_fail_W2_rate`: the fixed-margin gate fails with probability
    at most `((Wt S₂ + Wt' G)/m₀) · D²/n`, the `gate_fail` field of `DoubleWild.SignedInputs`.
  The older sup-norm version `truncated_covariance_average` is kept for reference.
-/
import SelfNormalized.Section813

open MeasureTheory Real

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section813

/-! ## Truncation and integrability -/

theorem cut_tail {t : ℝ} (ht : 0 < t) (x : ℝ) : |x - cut t x| ≤ x ^ 4 / t ^ 3 := by
  unfold cut
  split_ifs with h
  · simp; positivity
  · push_neg at h
    rw [sub_zero, le_div_iff₀ (by positivity)]
    have hx : 0 < |x| := ht.trans h
    have h3 : t ^ 3 ≤ |x| ^ 3 := pow_le_pow_left₀ ht.le h.le 3
    have : x ^ 4 = |x| * |x| ^ 3 := by
      have h4 : x ^ 4 = (x ^ 2) ^ 2 := by ring
      rw [h4, ← sq_abs x]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h3 hx.le

/-! ## Cauchy–Schwarz for integrals -/

theorem cs_abs_integral {β : Type*} [MeasurableSpace β] (μ : Measure β) (g h : β → ℝ)
    (hg2 : Integrable (fun x => g x ^ 2) μ) (hh2 : Integrable (fun x => h x ^ 2) μ)
    (hgh : Integrable (fun x => g x * h x) μ) :
    (∫ x, |g x * h x| ∂μ) ^ 2 ≤ (∫ x, g x ^ 2 ∂μ) * ∫ x, h x ^ 2 ∂μ := by
  set A := ∫ x, g x ^ 2 ∂μ
  set B := ∫ x, h x ^ 2 ∂μ
  set C := ∫ x, |g x * h x| ∂μ
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have quad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := by
    intro t
    have pw : (fun x => (t * |g x| - |h x|) ^ 2) =
        fun x => t ^ 2 * g x ^ 2 - 2 * t * |g x * h x| + h x ^ 2 := by
      ext x; rw [abs_mul]; nlinarith [sq_abs (g x), sq_abs (h x)]
    have I1 : Integrable (fun x => t ^ 2 * g x ^ 2) μ := hg2.const_mul _
    have I2 : Integrable (fun x => 2 * t * |g x * h x|) μ := hgh.abs.const_mul _
    have I12 : Integrable (fun x => t ^ 2 * g x ^ 2 - 2 * t * |g x * h x|) μ := I1.sub I2
    have := integral_nonneg (μ := μ) fun x => sq_nonneg (t * |g x| - |h x|)
    rw [pw, integral_add I12 hh2, integral_sub I1 I2, integral_const_mul, integral_const_mul] at this
    linarith
  rcases hA.eq_or_lt with h0 | hpos
  · -- `A = 0` forces `C = 0`
    have hC0 : C = 0 := by
      by_contra hne
      have hCp : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
      have := quad ((B + 1) / (2 * C))
      rw [← h0] at this
      have e : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp; ring
      nlinarith
    rw [hC0, ← h0]; simp
  · have := quad (C / A)
    have e1 : (C / A) ^ 2 * A = C ^ 2 / A := by field_simp; ring
    have e2 : 2 * (C / A) * C = 2 * (C ^ 2 / A) := by field_simp; ring
    rw [e1, e2] at this
    have : C ^ 2 / A ≤ B := by linarith
    rw [div_le_iff₀ hpos] at this
    linarith

/-- **(W8) with second moments only**: `|E_Q f − m_P| ≤ e^L (|a| |Cov_P(f,v)| + a² (Var_P f)^{1/2} (E_P v⁴)^{1/2})`. -/
theorem tilt_mean_expansion_sm {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (f v : α → ℝ) (fm : Measurable f)
    (vm : Measurable v) {a L V W : ℝ} (fb : ∀ x, |f x| ≤ V) (vb : ∀ x, |v x| ≤ W)
    (cap : ∀ x, |a * v x| ≤ L) (hL : L ≤ 1) :
    |(∫ x, f x ∂(rowTilt P (fun x => a * v x) (measurable_const.mul vm) cap : Measure α)) -
        ∫ x, f x ∂(P : Measure α)| ≤
      exp L * (|a| * |∫ x, (f x - ∫ z, f z ∂(P : Measure α)) * v x ∂(P : Measure α)| +
        a ^ 2 * (√(∫ x, (f x - ∫ z, f z ∂(P : Measure α)) ^ 2 ∂(P : Measure α)) *
          √(∫ x, v x ^ 4 ∂(P : Measure α)))) := by
  set μ : Measure α := (P : Measure α)
  set mP := ∫ z, f z ∂μ with hmP
  set Z := ∫ x, exp (a * v x) ∂μ with hZ
  have hcap := fun x => abs_le.mp (cap x)
  have gm : Measurable fun x => a * v x := measurable_const.mul vm
  have em : Measurable fun x => exp (a * v x) := measurable_exp.comp gm
  have eb : ∀ x, |exp (a * v x)| ≤ exp L := fun x => by
    rw [abs_of_pos (exp_pos _)]; exact exp_le_exp.mpr (hcap x).2
  have eint : Integrable (fun x => exp (a * v x)) μ := integrable_of_abs_le μ em eb
  have fint : Integrable f μ := integrable_of_abs_le μ fm fb
  have hmPabs : |mP| ≤ V := by
    calc |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂μ := integral_mono fint.abs (integrable_const V) fun z => fb z
      _ = V := by simp [μ]
  have fcb : ∀ x, |f x - mP| ≤ 2 * V := fun x => by
    have := abs_sub (f x) mP; linarith [fb x]
  have Zlow : exp (-L) ≤ Z := by
    have := integral_mono (integrable_const (μ := μ) (exp (-L))) eint
      (fun x => exp_le_exp.mpr (by linarith [(hcap x).1]))
    simpa [μ] using this
  have Zpos : 0 < Z := lt_of_lt_of_le (exp_pos _) Zlow
  have Zinv : 1 / Z ≤ exp L := by
    rw [div_le_iff₀ Zpos]
    have := mul_le_mul_of_nonneg_left Zlow (exp_pos L).le
    rwa [← exp_add, add_neg_cancel, exp_zero] at this
  -- exact representation of the drift
  have hQ : (∫ x, f x ∂(rowTilt P (fun x => a * v x) gm cap : Measure α)) =
      (1 / Z) * ∫ x, exp (a * v x) * f x ∂μ := by
    show (∫ x, f x ∂(μ.tilted fun x => a * v x)) = _
    rw [integral_tilted, ← integral_const_mul]
    congr 1; ext x; simp only [smul_eq_mul]; rw [hZ]; ring
  have efint : Integrable (fun x => exp (a * v x) * (f x - mP)) μ :=
    integrable_of_abs_le μ (em.mul (fm.sub measurable_const)) (C := exp L * (2 * V)) fun x => by
      rw [abs_mul]; exact mul_le_mul (eb x) (fcb x) (abs_nonneg _) (exp_pos _).le
  have hdiff : (1 / Z) * (∫ x, exp (a * v x) * f x ∂μ) - mP =
      (1 / Z) * ∫ x, exp (a * v x) * (f x - mP) ∂μ := by
    have e1 : (∫ x, exp (a * v x) * (f x - mP) ∂μ) =
        (∫ x, exp (a * v x) * f x ∂μ) - mP * Z := by
      have h1 : Integrable (fun x => exp (a * v x) * f x) μ :=
        integrable_of_abs_le μ (em.mul fm) (C := exp L * V) fun x => by
          rw [abs_mul]; exact mul_le_mul (eb x) (fb x) (abs_nonneg _) (exp_pos _).le
      simp_rw [mul_sub]
      rw [integral_sub h1 (eint.mul_const mP), integral_mul_const, hZ]; ring
    rw [e1]; field_simp; ring
  -- Taylor remainder
  set r := fun x => exp (a * v x) - 1 - a * v x with hr
  have rb : ∀ x, |r x| ≤ a ^ 2 * v x ^ 2 := fun x => by
    have := abs_exp_sub_one_sub_id_le ((cap x).trans hL)
    simpa [hr, mul_pow] using this
  have v2int : Integrable (fun x => v x ^ 2) μ :=
    integrable_of_abs_le μ (vm.pow_const 2) (C := W ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (vb x) 2
  have fvint : Integrable (fun x => (f x - mP) * v x) μ :=
    integrable_of_abs_le μ ((fm.sub measurable_const).mul vm) (C := 2 * V * W) fun x => by
      rw [abs_mul]; exact mul_le_mul (fcb x) (vb x) (abs_nonneg _) (by linarith [abs_nonneg (f x - mP), fcb x])
  have rm : Measurable r := ((em.sub measurable_const).sub gm)
  have rfint : Integrable (fun x => r x * (f x - mP)) μ :=
    integrable_of_abs_le μ (rm.mul (fm.sub measurable_const))
      (C := (exp L + 1 + L) * (2 * V)) fun x => by
        rw [abs_mul]
        have hrx : |r x| ≤ exp L + 1 + L := by
          calc |r x| = |exp (a * v x) - 1 - a * v x| := rfl
            _ ≤ |exp (a * v x)| + 1 + |a * v x| := by
                have h1 := abs_sub (exp (a * v x) - 1) (a * v x)
                have h2 := abs_sub (exp (a * v x)) 1
                simp only [abs_one] at h2
                linarith
            _ ≤ exp L + 1 + L := by linarith [eb x, cap x]
        exact mul_le_mul hrx (fcb x) (abs_nonneg _) ((abs_nonneg _).trans hrx)
  have split : (∫ x, exp (a * v x) * (f x - mP) ∂μ) =
      a * (∫ x, (f x - mP) * v x ∂μ) + ∫ x, r x * (f x - mP) ∂μ := by
    have pw : ∀ x, exp (a * v x) * (f x - mP) =
        (f x - mP) + a * ((f x - mP) * v x) + r x * (f x - mP) := fun x => by
      simp only [hr]; ring
    simp_rw [pw]
    have I1 : Integrable (fun x => f x - mP) μ := fint.sub (integrable_const mP)
    have I2 : Integrable (fun x => a * ((f x - mP) * v x)) μ := fvint.const_mul a
    have I12 : Integrable (fun x => f x - mP + a * ((f x - mP) * v x)) μ := I1.add I2
    rw [integral_add I12 rfint, integral_add I1 I2, integral_sub fint (integrable_const mP),
      integral_const_mul]
    simp [μ, hmP]
  have rbound : |∫ x, r x * (f x - mP) ∂μ| ≤
      a ^ 2 * (√(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ)) := by
    have g2 : Integrable (fun x => (f x - mP) ^ 2) μ :=
      integrable_of_abs_le μ ((fm.sub measurable_const).pow_const 2) (C := (2 * V) ^ 2)
        fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (fcb x) 2
    have h4 : Integrable (fun x => (v x ^ 2) ^ 2) μ :=
      integrable_of_abs_le μ ((vm.pow_const 2).pow_const 2) (C := (W ^ 2) ^ 2) fun x => by
        rw [abs_pow, abs_pow]
        exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (vb x) 2) 2
    have gh : Integrable (fun x => (f x - mP) * v x ^ 2) μ :=
      integrable_of_abs_le μ ((fm.sub measurable_const).mul (vm.pow_const 2))
        (C := 2 * V * W ^ 2) fun x => by
          rw [abs_mul, abs_pow]
          exact mul_le_mul (fcb x) (pow_le_pow_left₀ (abs_nonneg _) (vb x) 2) (by positivity)
            (le_trans (abs_nonneg _) (fcb x))
    have cs := cs_abs_integral μ (fun x => f x - mP) (fun x => v x ^ 2) g2 h4 gh
    have e4 : (fun x => (v x ^ 2) ^ 2) = fun x => v x ^ 4 := by ext x; ring
    simp only [e4] at cs
    have hC0 : 0 ≤ ∫ x, |(f x - mP) * v x ^ 2| ∂μ := integral_nonneg fun _ => abs_nonneg _
    have csq : (∫ x, |(f x - mP) * v x ^ 2| ∂μ) ≤
        √(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ) := by
      rw [← Real.sqrt_mul (integral_nonneg fun _ => sq_nonneg _)]
      exact Real.le_sqrt_of_sq_le cs
    calc |∫ x, r x * (f x - mP) ∂μ| ≤ ∫ x, |r x * (f x - mP)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, a ^ 2 * |(f x - mP) * v x ^ 2| ∂μ := by
          apply integral_mono rfint.abs (gh.abs.const_mul _)
          intro x
          show |r x * (f x - mP)| ≤ a ^ 2 * |(f x - mP) * v x ^ 2|
          rw [abs_mul, abs_mul, abs_pow, sq_abs]
          have h1 := rb x
          have : 0 ≤ |f x - mP| := abs_nonneg _
          nlinarith [abs_nonneg (r x)]
      _ = a ^ 2 * ∫ x, |(f x - mP) * v x ^ 2| ∂μ := integral_const_mul _ _
      _ ≤ a ^ 2 * (√(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ)) :=
          mul_le_mul_of_nonneg_left csq (sq_nonneg _)
  rw [hQ, hdiff, split, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Z)]
  have tri : |a * (∫ x, (f x - mP) * v x ∂μ) + ∫ x, r x * (f x - mP) ∂μ| ≤
      |a| * |∫ x, (f x - mP) * v x ∂μ| + a ^ 2 * (√(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ)) := by
    have := abs_add (a * (∫ x, (f x - mP) * v x ∂μ)) (∫ x, r x * (f x - mP) ∂μ)
    rw [abs_mul] at this; linarith
  have nn : 0 ≤ |a| * |∫ x, (f x - mP) * v x ∂μ| + a ^ 2 * (√(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ)) :=
    (abs_nonneg _).trans tri
  calc 1 / Z * |a * (∫ x, (f x - mP) * v x ∂μ) + ∫ x, r x * (f x - mP) ∂μ|
      ≤ 1 / Z * (|a| * |∫ x, (f x - mP) * v x ∂μ| + a ^ 2 * (√(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ))) :=
        mul_le_mul_of_nonneg_left tri (by positivity)
    _ ≤ exp L * (|a| * |∫ x, (f x - mP) * v x ∂μ| + a ^ 2 * (√(∫ x, (f x - mP) ^ 2 ∂μ) * √(∫ x, v x ^ 4 ∂μ))) :=
        mul_le_mul_of_nonneg_right Zinv nn


section DataIntegrability

variable {p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K : ℝ} (data : dataClass P M κ K)
include data

theorem data_sq_integrable (l : Fin p) :
    Integrable (fun x : Vec p => x l ^ 2) (P : Measure (Vec p)) :=
  ((integrable_const (1 : ℝ)).add (data.1 l).2.2.1).mono'
    ((measurable_pi_apply l).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun x => by
      show ‖x l ^ 2‖ ≤ 1 + x l ^ 4
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (x l ^ 2 - 1)])

theorem data_integrable (l : Fin p) :
    Integrable (fun x : Vec p => x l) (P : Measure (Vec p)) :=
  ((integrable_const (1 : ℝ)).add (data_sq_integrable P data l)).mono'
    (measurable_pi_apply l).aestronglyMeasurable
    (ae_of_all _ fun x => by
      show ‖x l‖ ≤ 1 + x l ^ 2
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|x l| - 1), sq_abs (x l), abs_nonneg (x l)])

end DataIntegrability

/-! ## The truncated spectral bound -/

/-- **Truncated spectral bound** (proof of Lemma 8.13.1, with the cut coordinates
`U_l = Y_l 1{|Y_l| ≤ τ}`). For a bounded statistic `f` with `P`-mean `m`,
`p⁻¹ Σ_l (E[(f − m) U_l])² ≤ 8 K V²/p + 8 V² M²/τ⁶`. The first term is the spectral bound
applied to `Y`, the second the truncation error `|E[(f − m)(Y_l − U_l)]| ≤ 2 V M / τ³`. -/
theorem truncated_covariance_average {p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p))
    {M κ K V τ : ℝ} (data : dataClass P M κ K) (hK : 0 < K) (hτ : 0 < τ)
    (f : Vec p → ℝ) (fm : Measurable f) (fb : ∀ x, |f x| ≤ V) :
    (∑ l, (∫ x, (f x - ∫ z, f z ∂(P : Measure (Vec p))) * cut τ (x l)
        ∂(P : Measure (Vec p))) ^ 2) / p ≤
      8 * K * V ^ 2 / p + 8 * V ^ 2 * M ^ 2 / τ ^ 6 := by
  set μ : Measure (Vec p) := (P : Measure (Vec p))
  set m := ∫ z, f z ∂μ with hm
  have fint : Integrable f μ := integrable_of_abs_le μ fm fb
  have hmabs : |m| ≤ V := by
    calc |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂μ := integral_mono fint.abs (integrable_const V) fun z => fb z
      _ = V := by simp [μ]
  have gb : ∀ x, |f x - m| ≤ 2 * V := fun x => by
    have := abs_sub (f x) m; linarith [fb x]
  have hV : 0 ≤ V := le_trans (abs_nonneg _) hmabs
  have gm : Measurable fun x => f x - m := fm.sub measurable_const
  -- spectral part
  have spec := spectral_covariance_sum P data hK (fun x => f x - m) gm gb
  have g2 : (∫ x, (f x - m) ^ 2 ∂μ) ≤ 4 * V ^ 2 := by
    calc (∫ x, (f x - m) ^ 2 ∂μ) ≤ ∫ _x, (2 * V) ^ 2 ∂μ := by
          apply integral_mono (integrable_of_abs_le μ (gm.pow_const 2) (C := (2 * V) ^ 2)
            fun x => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (gb x) 2)
            (integrable_const _)
          intro x
          show (f x - m) ^ 2 ≤ (2 * V) ^ 2
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (gb x) 2
      _ = 4 * V ^ 2 := by simp [μ]; ring
  have specB : ∑ l, (∫ x, (f x - m) * x l ∂μ) ^ 2 ≤ 4 * K * V ^ 2 := by
    calc _ ≤ K * ∫ x, (f x - m) ^ 2 ∂μ := spec
      _ ≤ K * (4 * V ^ 2) := mul_le_mul_of_nonneg_left g2 hK.le
      _ = 4 * K * V ^ 2 := by ring
  -- truncation part
  have trunc : ∀ l, |∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ| ≤ 2 * V * M / τ ^ 3 := by
    intro l
    have x4 := (data.1 l).2.2.1
    have x1 := data_integrable P data l
    have cm : Measurable fun x : Vec p => cut τ (x l) :=
      (cut_measurable τ).comp (measurable_pi_apply l)
    calc |∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ|
        ≤ ∫ x, |(f x - m) * (x l - cut τ (x l))| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, 2 * V * (x l ^ 4 / τ ^ 3) ∂μ := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            ((x4.div_const _).const_mul _)
          refine ae_of_all _ fun x => ?_
          show |(f x - m) * (x l - cut τ (x l))| ≤ 2 * V * (x l ^ 4 / τ ^ 3)
          rw [abs_mul]
          exact mul_le_mul (gb x) (cut_tail hτ _) (abs_nonneg _) (by positivity)
      _ = 2 * V / τ ^ 3 * ∫ x, x l ^ 4 ∂μ := by
          rw [integral_const_mul, integral_div]; ring
      _ ≤ 2 * V / τ ^ 3 * M := mul_le_mul_of_nonneg_left (data.1 l).2.2.2 (by positivity)
      _ = 2 * V * M / τ ^ 3 := by ring
  -- combine
  have split : ∀ l, (∫ x, (f x - m) * cut τ (x l) ∂μ) =
      (∫ x, (f x - m) * x l ∂μ) - ∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ := by
    intro l
    have x1 := data_integrable P data l
    have cm : Measurable fun x : Vec p => cut τ (x l) :=
      (cut_measurable τ).comp (measurable_pi_apply l)
    have A1 : Integrable (fun x => (f x - m) * x l) μ :=
      (x1.abs.const_mul (2 * V)).mono' (gm.mul (measurable_pi_apply l)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          show ‖(f x - m) * x l‖ ≤ 2 * V * |x l|
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (gb x) (abs_nonneg _))
    have A2 : Integrable (fun x => (f x - m) * (x l - cut τ (x l))) μ :=
      ((x1.abs.const_mul (2 * V)).const_mul 2).mono'
        (gm.mul ((measurable_pi_apply l).sub cm)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          show ‖(f x - m) * (x l - cut τ (x l))‖ ≤ 2 * (2 * V * |x l|)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |x l - cut τ (x l)| ≤ 2 * |x l| := by
            have := abs_sub (x l) (cut τ (x l)); linarith [abs_cut_le τ (x l)]
          nlinarith [gb x, abs_nonneg (f x - m), abs_nonneg (x l - cut τ (x l)), abs_nonneg (x l)])
    rw [← integral_sub A1 A2]
    congr 1; ext x; ring
  have each : ∀ l, (∫ x, (f x - m) * cut τ (x l) ∂μ) ^ 2 ≤
      2 * (∫ x, (f x - m) * x l ∂μ) ^ 2 + 2 * (2 * V * M / τ ^ 3) ^ 2 := by
    intro l
    rw [split l]
    have t := trunc l
    have t2 : (∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ) ^ 2 ≤ (2 * V * M / τ ^ 3) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) t 2
    nlinarith [sq_nonneg ((∫ x, (f x - m) * x l ∂μ) + ∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ)]
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have sumB : ∑ l, (∫ x, (f x - m) * cut τ (x l) ∂μ) ^ 2 ≤
      2 * (4 * K * V ^ 2) + p * (2 * (2 * V * M / τ ^ 3) ^ 2) := by
    calc _ ≤ ∑ l, (2 * (∫ x, (f x - m) * x l ∂μ) ^ 2 + 2 * (2 * V * M / τ ^ 3) ^ 2) :=
          Finset.sum_le_sum fun l _ => each l
      _ = 2 * ∑ l, (∫ x, (f x - m) * x l ∂μ) ^ 2 + p * (2 * (2 * V * M / τ ^ 3) ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ _ := by linarith
  rw [div_le_iff₀ hp]
  calc _ ≤ 2 * (4 * K * V ^ 2) + p * (2 * (2 * V * M / τ ^ 3) ^ 2) := sumB
    _ = (8 * K * V ^ 2 / p + 8 * V ^ 2 * M ^ 2 / τ ^ 6) * p := by
        field_simp; ring

theorem cut_tail_sq {t : ℝ} (ht : 0 < t) (x : ℝ) : (x - cut t x) ^ 2 ≤ x ^ 4 / t ^ 2 := by
  unfold cut
  split_ifs with h
  · simp; positivity
  · push_neg at h
    rw [sub_zero, le_div_iff₀ (by positivity)]
    have h2 : t ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ ht.le h.le 2
    have : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left h2 (sq_nonneg _)

/-- **Truncated spectral bound with second moments.** With `S = Var_P f`,
`p⁻¹ Σ_l (E[(f − m) U_l])² ≤ 2 K S/p + 2 S M/τ²`. The sup bound on `f` is used only for
integrability. -/
theorem truncated_covariance_average_sm {p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p))
    {M κ K V τ : ℝ} (data : dataClass P M κ K) (hK : 0 < K) (hτ : 0 < τ)
    (f : Vec p → ℝ) (fm : Measurable f) (fb : ∀ x, |f x| ≤ V) :
    (∑ l, (∫ x, (f x - ∫ z, f z ∂(P : Measure (Vec p))) * cut τ (x l)
        ∂(P : Measure (Vec p))) ^ 2) / p ≤
      2 * K * (∫ x, (f x - ∫ z, f z ∂(P : Measure (Vec p))) ^ 2 ∂(P : Measure (Vec p))) / p +
      2 * (∫ x, (f x - ∫ z, f z ∂(P : Measure (Vec p))) ^ 2 ∂(P : Measure (Vec p))) * M / τ ^ 2 := by
  set μ : Measure (Vec p) := (P : Measure (Vec p))
  set m := ∫ z, f z ∂μ with hm
  set S := ∫ x, (f x - m) ^ 2 ∂μ with hS
  have hS0 : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have fint : Integrable f μ := integrable_of_abs_le μ fm fb
  have hmabs : |m| ≤ V := by
    calc |∫ z, f z ∂μ| ≤ ∫ z, |f z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂μ := integral_mono fint.abs (integrable_const V) fun z => fb z
      _ = V := by simp [μ]
  have gb : ∀ x, |f x - m| ≤ 2 * V := fun x => by
    have := abs_sub (f x) m; linarith [fb x]
  have gm : Measurable fun x => f x - m := fm.sub measurable_const
  have g2 : Integrable (fun x => (f x - m) ^ 2) μ :=
    integrable_of_abs_le μ (gm.pow_const 2) (C := (2 * V) ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (gb x) 2
  have spec : ∑ l, (∫ x, (f x - m) * x l ∂μ) ^ 2 ≤ K * S :=
    spectral_covariance_sum P data hK (fun x => f x - m) gm gb
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => by positivity)
    ((data.1 (0 : Fin p)).2.2.2 : (∫ x, x 0 ^ 4 ∂μ) ≤ M)
  have trunc : ∀ l, (∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ) ^ 2 ≤ S * (M / τ ^ 2) := by
    intro l
    have x4 := (data.1 l).2.2.1
    have x2 := data_sq_integrable P data l
    have cm : Measurable fun x : Vec p => cut τ (x l) :=
      (cut_measurable τ).comp (measurable_pi_apply l)
    have hm' : Measurable fun x : Vec p => x l - cut τ (x l) := (measurable_pi_apply l).sub cm
    have d2 : Integrable (fun x : Vec p => (x l - cut τ (x l)) ^ 2) μ :=
      (x2.const_mul 4).mono' (hm'.pow_const 2).aestronglyMeasurable (ae_of_all _ fun x => by
        show ‖(x l - cut τ (x l)) ^ 2‖ ≤ 4 * x l ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : |x l - cut τ (x l)| ≤ 2 * |x l| := by
          have := abs_sub (x l) (cut τ (x l)); linarith [abs_cut_le τ (x l)]
        have := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, sq_abs] at this; linarith)
    have gd : Integrable (fun x => (f x - m) * (x l - cut τ (x l))) μ :=
      (d2.add (integrable_const 1)).const_mul (2 * V) |>.mono' (gm.mul hm').aestronglyMeasurable
        (ae_of_all _ fun x => by
          show ‖(f x - m) * (x l - cut τ (x l))‖ ≤ 2 * V * ((x l - cut τ (x l)) ^ 2 + 1)
          rw [Real.norm_eq_abs, abs_mul]
          have hV : 0 ≤ V := le_trans (abs_nonneg _) hmabs
          have : |x l - cut τ (x l)| ≤ (x l - cut τ (x l)) ^ 2 + 1 := by
            nlinarith [sq_abs (x l - cut τ (x l)), sq_nonneg (|x l - cut τ (x l)| - 1)]
          exact mul_le_mul (gb x) this (abs_nonneg _) (by positivity))
    have cs := cs_abs_integral μ (fun x => f x - m) (fun x => x l - cut τ (x l)) g2 d2 gd
    have tail : (∫ x, (x l - cut τ (x l)) ^ 2 ∂μ) ≤ M / τ ^ 2 := by
      calc (∫ x, (x l - cut τ (x l)) ^ 2 ∂μ) ≤ ∫ x, x l ^ 4 / τ ^ 2 ∂μ :=
            integral_mono d2 (x4.div_const _) fun x => cut_tail_sq hτ (x l)
        _ = (∫ x, x l ^ 4 ∂μ) / τ ^ 2 := integral_div _ _
        _ ≤ M / τ ^ 2 := div_le_div_of_nonneg_right (data.1 l).2.2.2 (by positivity)
    calc (∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ) ^ 2
        = |∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ| ^ 2 := (sq_abs _).symm
      _ ≤ (∫ x, |(f x - m) * (x l - cut τ (x l))| ∂μ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) abs_integral_le_integral_abs 2
      _ ≤ S * ∫ x, (x l - cut τ (x l)) ^ 2 ∂μ := cs
      _ ≤ S * (M / τ ^ 2) := mul_le_mul_of_nonneg_left tail hS0
  have split : ∀ l, (∫ x, (f x - m) * cut τ (x l) ∂μ) =
      (∫ x, (f x - m) * x l ∂μ) - ∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ := by
    intro l
    have x1 := data_integrable P data l
    have cm : Measurable fun x : Vec p => cut τ (x l) :=
      (cut_measurable τ).comp (measurable_pi_apply l)
    have A1 : Integrable (fun x => (f x - m) * x l) μ :=
      (x1.abs.const_mul (2 * V)).mono' (gm.mul (measurable_pi_apply l)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          show ‖(f x - m) * x l‖ ≤ 2 * V * |x l|
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (gb x) (abs_nonneg _))
    have A2 : Integrable (fun x => (f x - m) * (x l - cut τ (x l))) μ :=
      ((x1.abs.const_mul (2 * V)).const_mul 2).mono'
        (gm.mul ((measurable_pi_apply l).sub cm)).aestronglyMeasurable
        (ae_of_all _ fun x => by
          show ‖(f x - m) * (x l - cut τ (x l))‖ ≤ 2 * (2 * V * |x l|)
          rw [Real.norm_eq_abs, abs_mul]
          have h1 : |x l - cut τ (x l)| ≤ 2 * |x l| := by
            have := abs_sub (x l) (cut τ (x l)); linarith [abs_cut_le τ (x l)]
          nlinarith [gb x, abs_nonneg (f x - m), abs_nonneg (x l - cut τ (x l)), abs_nonneg (x l)])
    rw [← integral_sub A1 A2]
    congr 1; ext x; ring
  have each : ∀ l, (∫ x, (f x - m) * cut τ (x l) ∂μ) ^ 2 ≤
      2 * (∫ x, (f x - m) * x l ∂μ) ^ 2 + 2 * (S * (M / τ ^ 2)) := by
    intro l
    rw [split l]
    nlinarith [trunc l, sq_nonneg ((∫ x, (f x - m) * x l ∂μ) +
      ∫ x, (f x - m) * (x l - cut τ (x l)) ∂μ)]
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have sumB : ∑ l, (∫ x, (f x - m) * cut τ (x l) ∂μ) ^ 2 ≤
      2 * (K * S) + p * (2 * (S * (M / τ ^ 2))) := by
    calc _ ≤ ∑ l, (2 * (∫ x, (f x - m) * x l ∂μ) ^ 2 + 2 * (S * (M / τ ^ 2))) :=
          Finset.sum_le_sum fun l _ => each l
      _ = 2 * ∑ l, (∫ x, (f x - m) * x l ∂μ) ^ 2 + p * (2 * (S * (M / τ ^ 2))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp
      _ ≤ _ := by linarith
  rw [div_le_iff₀ hp]
  calc _ ≤ 2 * (K * S) + p * (2 * (S * (M / τ ^ 2))) := sumB
    _ = (2 * K * S / p + 2 * S * M / τ ^ 2) * p := by field_simp; ring

/-! ## A half-average under a tilt: fluctuation plus squared drift -/

theorem tilted_half_square_core {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    (f g : α → ℝ) (fm : Measurable f) (gm : Measurable g) {L V : ℝ} (fb : ∀ x, |f x| ≤ V)
    (cap : ∀ x, |g x| ≤ L) {n : ℕ} [NeZero n] (I : Finset (Fin n)) (hI : I.card ≤ n) :
    (∫ x, (blockAverage I (fun y => f y - ∫ z, f z ∂(P : Measure α)) x) ^ 2
        ∂sample (rowTilt P g gm cap) n) ≤
      2 * (exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α)) / n +
      2 * ((∫ z, f z ∂(rowTilt P g gm cap : Measure α)) - ∫ z, f z ∂(P : Measure α)) ^ 2 := by
  set Q := rowTilt P g gm cap
  set mP := ∫ z, f z ∂(P : Measure α)
  set mQ := ∫ z, f z ∂(Q : Measure α)
  have f2P : Integrable (fun y => f y ^ 2) (P : Measure α) :=
    integrable_of_abs_le _ (fm.pow_const 2) (C := V ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (fb x) 2
  have fQ : Integrable f (Q : Measure α) := integrable_of_abs_le _ fm fb
  have secQ : (∫ y, f y ^ 2 ∂(Q : Measure α)) ≤ exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α) :=
    tilted_expectation_bound P gm cap f2P fun _ => sq_nonneg _
  have fluct := ret_half_centered_square Q f fm fb secQ I
  set A := blockAverage I (fun y => f y - mQ)
  set c := (I.card : ℝ) / n * (mQ - mP)
  have hsplit : ∀ x, blockAverage I (fun y => f y - mP) x = A x + c := fun x =>
    blockAverage_shift I f mP mQ x
  have hcn : (I.card : ℝ) / n ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n)))]
    exact_mod_cast hI
  have hc2 : c ^ 2 ≤ (mQ - mP) ^ 2 := by
    have h0 : 0 ≤ (I.card : ℝ) / n := by positivity
    have h1 : ((I.card : ℝ) / n) ^ 2 ≤ 1 := by nlinarith
    show ((I.card : ℝ) / n * (mQ - mP)) ^ 2 ≤ (mQ - mP) ^ 2
    rw [mul_pow]; nlinarith [sq_nonneg (mQ - mP)]
  have Ameas : Measurable A := blockAverage_measurable I (fm.sub measurable_const)
  have hmQabs : |mQ| ≤ V := by
    calc |∫ z, f z ∂(Q : Measure α)| ≤ ∫ z, |f z| ∂(Q : Measure α) := abs_integral_le_integral_abs
      _ ≤ ∫ _z, V ∂(Q : Measure α) := integral_mono fQ.abs (integrable_const V) fun z => fb z
      _ = V := by simp
  have fqb : ∀ x, |f x - mQ| ≤ 2 * V := fun x => by
    have := abs_sub (f x) mQ; linarith [fb x]
  have Abd : ∀ x, |A x| ≤ I.card * (2 * V) / n := abs_blockAverage_le I fqb
  have A2int : Integrable (fun x => A x ^ 2) (sample Q n) :=
    integrable_of_abs_le _ (Ameas.pow_const 2) (C := (I.card * (2 * V) / n) ^ 2) fun x => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (Abd x) 2
  have lhsint : Integrable (fun x => (A x + c) ^ 2) (sample Q n) :=
    integrable_of_abs_le _ ((Ameas.add measurable_const).pow_const 2)
      (C := (I.card * (2 * V) / n + |c|) ^ 2) fun x => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_add (A x) c).trans (add_le_add_right (Abd x) _)) 2
  calc (∫ x, (blockAverage I (fun y => f y - mP) x) ^ 2 ∂sample Q n)
      = ∫ x, (A x + c) ^ 2 ∂sample Q n := by simp only [hsplit]
    _ ≤ ∫ x, (2 * A x ^ 2 + 2 * c ^ 2) ∂sample Q n := by
        apply integral_mono lhsint ((A2int.const_mul 2).add (integrable_const _))
        intro x
        show (A x + c) ^ 2 ≤ 2 * A x ^ 2 + 2 * c ^ 2
        nlinarith [sq_nonneg (A x - c)]
    _ = 2 * (∫ x, A x ^ 2 ∂sample Q n) + 2 * c ^ 2 := by
        rw [integral_add (A2int.const_mul 2) (integrable_const _), integral_const_mul]
        simp
    _ ≤ _ := by
        have h2 : 2 * (exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α)) / n =
            2 * ((exp (2 * L) * ∫ y, f y ^ 2 ∂(P : Measure α)) / n) := mul_div_assoc _ _ _
        rw [h2]
        linarith [hc2, fluct]

/-! ## (W9) averaged over the crossing coordinate -/

set_option maxHeartbeats 1000000 in
/-- **Lemma 8.13.1, witness-averaged (W9), with second moments.** For the tilts `exp(a_l U_l)` at
crossing coordinate `l` (`U_l = cut τ (Y_l)`, `|a_l| ≤ λ/√n`, `|a_l U_l| ≤ L₀ ≤ 1`) and a row
statistic `f` with `E_P f² ≤ S₂` (the sup bound is used only for integrability),
`p⁻¹ Σ_l E_l[(Ā)²] ≤ 2 e^{2L₀} S₂/n + 4 e^{2L₀} ((λ²/n)(2KS₂/p + 2S₂M/τ²) + S₂Mλ⁴/n²)`. -/
theorem witness_averaged_half_square {p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p))
    {M κ K V S2 τ L₀ lam : ℝ} (data : dataClass P M κ K) (hK : 0 < K) (hτ : 0 < τ)
    (f : Vec p → ℝ) (fm : Measurable f) (fb : ∀ x, |f x| ≤ V)
    (hS2 : (∫ y, f y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) {n : ℕ} [NeZero n]
    (a : Fin p → ℝ) (hL₀ : L₀ ≤ 1) (cap : ∀ l (x : Vec p), |a l * cut τ (x l)| ≤ L₀)
    (ha : ∀ l, |a l| ≤ lam / √(n : ℝ)) (I : Finset (Fin n)) (hI : I.card ≤ n) :
    (∑ l, ∫ x, (blockAverage I (fun y => f y - ∫ z, f z ∂(P : Measure (Vec p))) x) ^ 2
        ∂sample (rowTilt P (fun x => a l * cut τ (x l))
          (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n) / p
      ≤ 2 * exp (2 * L₀) * S2 / n + 4 * exp (2 * L₀) *
        (lam ^ 2 / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) + S2 * M * lam ^ 4 / n ^ 2) := by
  set μ : Measure (Vec p) := (P : Measure (Vec p))
  set m := ∫ z, f z ∂μ with hm
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hsq : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn.le
  have hS20 : 0 ≤ S2 := le_trans (integral_nonneg fun _ => sq_nonneg _) hS2
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => by positivity)
    ((data.1 (0 : Fin p)).2.2.2 : (∫ x, x 0 ^ 4 ∂μ) ≤ M)
  have var : (∫ x, (f x - m) ^ 2 ∂μ) ≤ S2 := (bounded_variance P f fm fb).trans hS2
  have var0 : 0 ≤ ∫ x, (f x - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  -- covariance coefficients and their average
  set c : Fin p → ℝ := fun l => ∫ x, (f x - m) * cut τ (x l) ∂μ with hc
  have cavg := truncated_covariance_average_sm P data hK hτ f fm fb
  have cavg' : (∑ l, c l ^ 2) / p ≤ 2 * K * S2 / p + 2 * S2 * M / τ ^ 2 := by
    refine cavg.trans ?_
    have h1 : 2 * K * (∫ x, (f x - m) ^ 2 ∂μ) / p ≤ 2 * K * S2 / p :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left var (by positivity)) hp.le
    have h2 : 2 * (∫ x, (f x - m) ^ 2 ∂μ) * M / τ ^ 2 ≤ 2 * S2 * M / τ ^ 2 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left var (by norm_num)) hM0
    linarith
  -- drift at each witness
  have drift : ∀ l, ((∫ z, f z ∂(rowTilt P (fun x => a l * cut τ (x l))
      (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l) :
        Measure (Vec p))) - m) ^ 2 ≤
      2 * exp (2 * L₀) * (lam ^ 2 / n * c l ^ 2 + S2 * M * lam ^ 4 / n ^ 2) := by
    intro l
    have vm : Measurable fun x : Vec p => cut τ (x l) :=
      (cut_measurable τ).comp (measurable_pi_apply l)
    have te := tilt_mean_expansion_sm P f (fun x => cut τ (x l)) fm vm fb
      (fun x => abs_cut_cap hτ.le (x l)) (cap l) hL₀
    have v4 : (∫ x, cut τ (x l) ^ 4 ∂μ) ≤ M := by
      have x4 := (data.1 l).2.2.1
      calc (∫ x, cut τ (x l) ^ 4 ∂μ) ≤ ∫ x, x l ^ 4 ∂μ := by
            apply integral_mono_of_nonneg (ae_of_all _ fun _ => by positivity) x4
            refine ae_of_all _ fun x => ?_
            show cut τ (x l) ^ 4 ≤ x l ^ 4
            have h4 : ∀ y : ℝ, y ^ 4 = |y| ^ 4 := fun y => by
              rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
            rw [h4, h4 (x l)]
            exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_le τ (x l)) 4
        _ ≤ M := (data.1 l).2.2.2
    have root : √(∫ x, (f x - m) ^ 2 ∂μ) * √(∫ x, cut τ (x l) ^ 4 ∂μ) ≤ √(S2 * M) := by
      rw [Real.sqrt_mul hS20]
      exact mul_le_mul (Real.sqrt_le_sqrt var) (Real.sqrt_le_sqrt v4) (Real.sqrt_nonneg _)
        (Real.sqrt_nonneg _)
    have ha2 : a l ^ 2 ≤ lam ^ 2 / n := by
      have := pow_le_pow_left₀ (abs_nonneg _) (ha l) 2
      rwa [sq_abs, div_pow, hsq] at this
    have ha4 : a l ^ 4 ≤ lam ^ 4 / n ^ 2 := by
      have : a l ^ 4 = (a l ^ 2) ^ 2 := by ring
      rw [this]
      calc (a l ^ 2) ^ 2 ≤ (lam ^ 2 / n) ^ 2 := pow_le_pow_left₀ (sq_nonneg _) ha2 2
        _ = lam ^ 4 / n ^ 2 := by ring
    set d := (∫ z, f z ∂(rowTilt P (fun x => a l * cut τ (x l))
      (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l) :
        Measure (Vec p))) - m
    have hd : |d| ≤ exp L₀ * (|a l| * |c l| + a l ^ 2 * √(S2 * M)) := by
      refine te.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      have := mul_le_mul_of_nonneg_left root (sq_nonneg (a l))
      show |a l| * |c l| + a l ^ 2 * (√(∫ x, (f x - m) ^ 2 ∂μ) *
        √(∫ x, cut τ (x l) ^ 4 ∂μ)) ≤ _
      linarith
    have hE : exp L₀ ^ 2 = exp (2 * L₀) := by rw [← exp_nat_mul]; norm_num
    have hsq2 : √(S2 * M) ^ 2 = S2 * M := Real.sq_sqrt (mul_nonneg hS20 hM0)
    have hd2 : d ^ 2 ≤ exp (2 * L₀) * (2 * (a l ^ 2 * c l ^ 2) + 2 * (S2 * M * a l ^ 4)) := by
      have h0 : 0 ≤ |a l| * |c l| + a l ^ 2 * √(S2 * M) := by positivity
      have := pow_le_pow_left₀ (abs_nonneg _) hd 2
      rw [sq_abs, mul_pow, hE] at this
      refine this.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
      have e1 : (|a l| * |c l|) ^ 2 = a l ^ 2 * c l ^ 2 := by rw [mul_pow, sq_abs, sq_abs]
      have e2 : (a l ^ 2 * √(S2 * M)) ^ 2 = S2 * M * a l ^ 4 := by
        rw [mul_pow, hsq2]; ring
      nlinarith [sq_nonneg (|a l| * |c l| - a l ^ 2 * √(S2 * M))]
    have c2 : a l ^ 2 * c l ^ 2 ≤ lam ^ 2 / n * c l ^ 2 :=
      mul_le_mul_of_nonneg_right ha2 (sq_nonneg _)
    have a4 : S2 * M * a l ^ 4 ≤ S2 * M * (lam ^ 4 / n ^ 2) :=
      mul_le_mul_of_nonneg_left ha4 (mul_nonneg hS20 hM0)
    calc d ^ 2 ≤ exp (2 * L₀) * (2 * (a l ^ 2 * c l ^ 2) + 2 * (S2 * M * a l ^ 4)) := hd2
      _ ≤ exp (2 * L₀) * (2 * (lam ^ 2 / n * c l ^ 2) + 2 * (S2 * M * (lam ^ 4 / n ^ 2))) := by
          apply mul_le_mul_of_nonneg_left _ (exp_pos _).le; linarith
      _ = 2 * exp (2 * L₀) * (lam ^ 2 / n * c l ^ 2 + S2 * M * lam ^ 4 / n ^ 2) := by ring
  -- per-witness bound
  have per : ∀ l, (∫ x, (blockAverage I (fun y => f y - m) x) ^ 2
      ∂sample (rowTilt P (fun x => a l * cut τ (x l))
        (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n) ≤
      2 * exp (2 * L₀) * S2 / n +
        4 * exp (2 * L₀) * (lam ^ 2 / n * c l ^ 2 + S2 * M * lam ^ 4 / n ^ 2) := by
    intro l
    have core := tilted_half_square_core P f (fun x => a l * cut τ (x l)) fm
      (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) fb (cap l) I hI
    have h1 : 2 * (exp (2 * L₀) * ∫ y, f y ^ 2 ∂μ) / n ≤ 2 * exp (2 * L₀) * S2 / n := by
      apply div_le_div_of_nonneg_right _ hn.le
      have := mul_le_mul_of_nonneg_left hS2 (exp_pos (2 * L₀)).le
      linarith
    have h2 := drift l
    linarith
  -- average
  rw [div_le_iff₀ hp]
  calc (∑ l, ∫ x, (blockAverage I (fun y => f y - m) x) ^ 2 ∂sample (rowTilt P
        (fun x => a l * cut τ (x l))
        (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n)
      ≤ ∑ l, (2 * exp (2 * L₀) * S2 / n +
        4 * exp (2 * L₀) * (lam ^ 2 / n * c l ^ 2 + S2 * M * lam ^ 4 / n ^ 2)) :=
        Finset.sum_le_sum fun l _ => per l
    _ = p * (2 * exp (2 * L₀) * S2 / n) + 4 * exp (2 * L₀) *
        (lam ^ 2 / n * ∑ l, c l ^ 2 + p * (S2 * M * lam ^ 4 / n ^ 2)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
    _ ≤ _ := by
        have hsum : ∑ l, c l ^ 2 ≤ p * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) := by
          have := cavg'
          rw [div_le_iff₀ hp] at this
          linarith
        have e : (0 : ℝ) ≤ 4 * exp (2 * L₀) * (lam ^ 2 / n) := by positivity
        have := mul_le_mul_of_nonneg_left hsum e
        nlinarith

/-! ## The (W2) width and its expectation -/

/-- The positive width (W2) on one half `I`: `L² Σ_k wt_k (Ā_k)² + (L²/n) Σ_j wt'_j ḡ_j`, where
`Ā_k` is the half-average of `f_k − E_P f_k` (covariance, mean and, with `w² ≤ L²`, cube
deviations) and `ḡ_j` the half-average of a nonnegative fourth-power statistic `(1+|U|)⁴`. -/
def W2Width {p m m' : ℕ} (P : ProbabilityMeasure (Vec p)) (L2 : ℝ) (wt : Fin m → ℝ)
    (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ) (g : Fin m' → Vec p → ℝ) {n : ℕ}
    (I : Finset (Fin n)) (x : Fin n → Vec p) : ℝ :=
  L2 * ∑ k, wt k * (blockAverage I (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 +
    L2 / n * ∑ j, wt' j * blockAverage I (g j) x

section W2

variable {p m m' : ℕ} (P : ProbabilityMeasure (Vec p)) {L2 V Gs : ℝ} (wt : Fin m → ℝ)
  (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ) (g : Fin m' → Vec p → ℝ)
  (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
  (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)

include fm fb gm gb in
theorem W2_integrable (Q : ProbabilityMeasure (Vec p)) {n : ℕ} [NeZero n] (I : Finset (Fin n)) :
    Integrable (W2Width P L2 wt f wt' g I) (sample Q n) := by
  have hA : ∀ k, Integrable (fun x => (blockAverage I
      (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2) (sample Q n) := by
    intro k
    have fP : Integrable (f k) (P : Measure (Vec p)) := integrable_of_abs_le _ (fm k) (fb k)
    have hmabs : |∫ z, f k z ∂(P : Measure (Vec p))| ≤ V := by
      calc _ ≤ ∫ z, |f k z| ∂(P : Measure (Vec p)) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, V ∂(P : Measure (Vec p)) :=
            integral_mono fP.abs (integrable_const V) fun z => fb k z
        _ = V := by simp
    have cb : ∀ y, |f k y - ∫ z, f k z ∂(P : Measure (Vec p))| ≤ 2 * V := fun y => by
      have := abs_sub (f k y) (∫ z, f k z ∂(P : Measure (Vec p))); linarith [fb k y]
    exact integrable_of_abs_le _
      ((blockAverage_measurable I ((fm k).sub measurable_const)).pow_const 2)
      (C := (I.card * (2 * V) / n) ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_blockAverage_le I cb x) 2
  have hG : ∀ j, Integrable (blockAverage I (g j)) (sample Q n) := fun j =>
    integrable_of_abs_le _ (blockAverage_measurable I (gm j)) (abs_blockAverage_le I (gb j))
  unfold W2Width
  exact ((integrable_finset_sum _ fun k _ => (hA k).const_mul (wt k)).const_mul L2).add
    ((integrable_finset_sum _ fun j _ => (hG j).const_mul (wt' j)).const_mul _)

include fm fb gm gb in
theorem W2_integral (Q : ProbabilityMeasure (Vec p)) {n : ℕ} [NeZero n] (I : Finset (Fin n)) :
    (∫ x, W2Width P L2 wt f wt' g I x ∂sample Q n) =
      L2 * ∑ k, wt k * (∫ x, (blockAverage I
        (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample Q n) +
      L2 / n * ∑ j, wt' j * ∫ x, blockAverage I (g j) x ∂sample Q n := by
  have fP : ∀ k, Integrable (f k) (P : Measure (Vec p)) := fun k =>
    integrable_of_abs_le _ (fm k) (fb k)
  have hA : ∀ k, Integrable (fun x => (blockAverage I
      (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2) (sample Q n) := by
    intro k
    have hmabs : |∫ z, f k z ∂(P : Measure (Vec p))| ≤ V := by
      calc _ ≤ ∫ z, |f k z| ∂(P : Measure (Vec p)) := abs_integral_le_integral_abs
        _ ≤ ∫ _z, V ∂(P : Measure (Vec p)) :=
            integral_mono (fP k).abs (integrable_const V) fun z => fb k z
        _ = V := by simp
    have cb : ∀ y, |f k y - ∫ z, f k z ∂(P : Measure (Vec p))| ≤ 2 * V := fun y => by
      have := abs_sub (f k y) (∫ z, f k z ∂(P : Measure (Vec p))); linarith [fb k y]
    exact integrable_of_abs_le _
      ((blockAverage_measurable I ((fm k).sub measurable_const)).pow_const 2)
      (C := (I.card * (2 * V) / n) ^ 2) fun x => by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_blockAverage_le I cb x) 2
  have hG : ∀ j, Integrable (blockAverage I (g j)) (sample Q n) := fun j =>
    integrable_of_abs_le _ (blockAverage_measurable I (gm j)) (abs_blockAverage_le I (gb j))
  unfold W2Width
  rw [integral_add ((integrable_finset_sum _ fun k _ => (hA k).const_mul (wt k)).const_mul L2)
    ((integrable_finset_sum _ fun j _ => (hG j).const_mul (wt' j)).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_finset_sum _ fun k _ => (hA k).const_mul (wt k),
    integral_finset_sum _ fun j _ => (hG j).const_mul (wt' j)]
  simp only [integral_const_mul]

include fm fb gm g0 gb in
/-- **Expected (W2) width under the original law** (zero tilt): at most
`L² (Σwt) S₂/n + (L²/n) (Σwt') G` when `E_P f_k² ≤ S₂` and `E_P g_j ≤ G`. With `L ≤ D` this is
`O(D²/n)`. -/
theorem W2_expected {n : ℕ} [NeZero n] (I : Finset (Fin n)) {Wt Wt' G S2 : ℝ} (hL2 : 0 ≤ L2)
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) :
    (∫ x, W2Width P L2 wt f wt' g I x ∂sample P n) ≤ L2 * Wt * S2 / n + L2 / n * (Wt' * G) := by
  rw [W2_integral P wt f wt' g fm fb gm gb P I]
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have each : ∀ k, (∫ x, (blockAverage I
      (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample P n) ≤ S2 / n := fun k =>
    ret_half_centered_square P (f k) (fm k) (fb k) (hS k) I
  have eachG : ∀ j, (∫ x, blockAverage I (g j) x ∂sample P n) ≤ G := fun j =>
    (mean_block_average P I (gm j) (gb j) (g0 j)).trans (hG j)
  have s1 : ∑ k, wt k * (∫ x, (blockAverage I
      (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample P n) ≤
      Wt * (S2 / n) := by
    calc _ ≤ ∑ k, wt k * (S2 / n) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (each k) (hwt k)
      _ = (∑ k, wt k) * (S2 / n) := by rw [Finset.sum_mul]
      _ ≤ Wt * (S2 / n) := mul_le_mul_of_nonneg_right hWt (div_nonneg hS0 hn.le)
  have s2 : ∑ j, wt' j * (∫ x, blockAverage I (g j) x ∂sample P n) ≤ Wt' * G := by
    calc _ ≤ ∑ j, wt' j * G := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (eachG j) (hwt' j)
      _ = (∑ j, wt' j) * G := by rw [Finset.sum_mul]
      _ ≤ Wt' * G := mul_le_mul_of_nonneg_right hWt' hG0
  have t1 := mul_le_mul_of_nonneg_left s1 hL2
  have t2 := mul_le_mul_of_nonneg_left s2 (by positivity : (0 : ℝ) ≤ L2 / n)
  calc _ ≤ L2 * (Wt * (S2 / n)) + L2 / n * (Wt' * G) := add_le_add t1 t2
    _ = _ := by ring

include fm fb gm g0 gb in
/-- **The gate of §8.13, Step 3, for the (W2) width.** With `L² ≤ D²`, the fixed-margin gate
`{W2 < m₀}` fails with probability at most `((Wt S₂ + Wt' G)/m₀) · D²/n`: the `gate_fail` field of
`DoubleWild.SignedInputs` with `r = D²/n`. -/
theorem gate_fail_W2 {n : ℕ} [NeZero n] (I : Finset (Fin n)) {Wt Wt' G S2 m₀ D2 : ℝ}
    (hL2 : 0 ≤ L2) (hLD : L2 ≤ D2)
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G)
    (hm₀ : 0 < m₀) :
    (sample P n).real {x | W2Width P L2 wt f wt' g I x < m₀}ᶜ ≤
      (Wt * S2 + Wt' * G) / m₀ * (D2 / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hWt0 : 0 ≤ Wt := le_trans (Finset.sum_nonneg fun k _ => hwt k) hWt
  have hWt'0 : 0 ≤ Wt' := le_trans (Finset.sum_nonneg fun j _ => hwt' j) hWt'
  have nonneg : ∀ x, 0 ≤ W2Width P L2 wt f wt' g I x := fun x => by
    unfold W2Width
    have h1 : 0 ≤ ∑ k, wt k * (blockAverage I
        (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 :=
      Finset.sum_nonneg fun k _ => mul_nonneg (hwt k) (sq_nonneg _)
    have h2 : 0 ≤ ∑ j, wt' j * blockAverage I (g j) x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (hwt' j) (by
        unfold blockAverage
        exact div_nonneg (Finset.sum_nonneg fun i _ => g0 j _) (Nat.cast_nonneg n))
    positivity
  have E := W2_expected P wt f wt' g fm fb gm g0 gb I hL2 hS hS0 hwt hwt' hWt hWt' hG hG0
  have E' : (∫ x, W2Width P L2 wt f wt' g I x ∂sample P n) ≤ (Wt * S2 + Wt' * G) * (D2 / n) := by
    refine E.trans ?_
    have : L2 * Wt * S2 / n + L2 / n * (Wt' * G) = (Wt * S2 + Wt' * G) * (L2 / n) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hLD hn.le) (by positivity)
  have := gate_fail_of_expected_width (sample P n) (W2Width P L2 wt f wt' g I) nonneg
    (W2_integrable P wt f wt' g fm fb gm gb P I) hm₀ E'
  simpa [div_mul_eq_mul_div] using this

include fm fb gm g0 gb in
/-- **Lemma 8.13.1 for the (W2) width, averaged over the crossing coordinate.** Under the tilts
`exp(a_l U_l)` of the witness `l`, the witness-averaged expectation of the (W2) width is at most
`L² (Σ wt) B + (L²/n)(Σ wt') e^{2L₀} G`, where `B` is the bound of
`witness_averaged_half_square`. -/
theorem witness_averaged_W2 [NeZero p] {M κ K τ L₀ lam : ℝ} (data : dataClass P M κ K)
    (hK : 0 < K) (hτ : 0 < τ) {n : ℕ} [NeZero n]
    (a : Fin p → ℝ) (hL₀ : L₀ ≤ 1) (cap : ∀ l (x : Vec p), |a l * cut τ (x l)| ≤ L₀)
    (ha : ∀ l, |a l| ≤ lam / √(n : ℝ)) (I : Finset (Fin n)) (hI : I.card ≤ n)
    {Wt Wt' G S2 : ℝ} (hL2 : 0 ≤ L2) (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j)
    (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) :
    (∑ l, ∫ x, W2Width P L2 wt f wt' g I x ∂sample (rowTilt P (fun x => a l * cut τ (x l))
        (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n) / p
      ≤ L2 * Wt * (2 * exp (2 * L₀) * S2 / n + 4 * exp (2 * L₀) *
          (lam ^ 2 / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) +
            S2 * M * lam ^ 4 / n ^ 2)) + L2 / n * (Wt' * (exp (2 * L₀) * G)) := by
  set B := 2 * exp (2 * L₀) * S2 / n + 4 * exp (2 * L₀) *
          (lam ^ 2 / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) +
            S2 * M * lam ^ 4 / n ^ 2) with hB
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => by positivity)
    ((data.1 (0 : Fin p)).2.2.2 : (∫ x, x 0 ^ 4 ∂(P : Measure (Vec p))) ≤ M)
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  set Q : Fin p → ProbabilityMeasure (Vec p) := fun l => rowTilt P (fun x => a l * cut τ (x l))
    (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l) with hQ
  -- per statistic, summed over witnesses
  have sumA : ∀ k, ∑ l, (∫ x, (blockAverage I
      (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample (Q l) n) ≤ p * B := by
    intro k
    have := witness_averaged_half_square P data hK hτ (f k) (fm k) (fb k) (hS k) a hL₀ cap ha I hI
    rw [div_le_iff₀ hp] at this
    refine le_of_le_of_eq this ?_
    rw [hB]; ring
  have sumG : ∀ j, ∑ l, (∫ x, blockAverage I (g j) x ∂sample (Q l) n) ≤
      p * (exp (2 * L₀) * G) := by
    intro j
    have each : ∀ l, (∫ x, blockAverage I (g j) x ∂sample (Q l) n) ≤ exp (2 * L₀) * G := by
      intro l
      have gP : Integrable (g j) (P : Measure (Vec p)) := integrable_of_abs_le _ (gm j) (gb j)
      refine (mean_block_average (Q l) I (gm j) (gb j) (g0 j)).trans ?_
      refine (tilted_expectation_bound P _ (cap l) gP (g0 j)).trans ?_
      exact mul_le_mul_of_nonneg_left (hG j) (exp_pos _).le
    calc _ ≤ ∑ _l : Fin p, exp (2 * L₀) * G := Finset.sum_le_sum fun l _ => each l
      _ = p * (exp (2 * L₀) * G) := by simp
  have perl : ∀ l, (∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n) =
      L2 * ∑ k, wt k * (∫ x, (blockAverage I
        (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample (Q l) n) +
      L2 / n * ∑ j, wt' j * ∫ x, blockAverage I (g j) x ∂sample (Q l) n := fun l =>
    W2_integral P wt f wt' g fm fb gm gb (Q l) I
  have hB0 : 0 ≤ B := by
    have t1 : 0 ≤ 2 * K * S2 / p := by positivity
    have t2 : 0 ≤ 2 * S2 * M / τ ^ 2 := by positivity
    have t3 : 0 ≤ lam ^ 2 / n * (2 * K * S2 / p + 2 * S2 * M / τ ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg t1 t2)
    have t4 : 0 ≤ S2 * M * lam ^ 4 / n ^ 2 := by positivity
    have t5 : 0 ≤ 2 * exp (2 * L₀) * S2 / n := by positivity
    have t6 : 0 ≤ 4 * exp (2 * L₀) * (lam ^ 2 / n * (2 * K * S2 / p +
        2 * S2 * M / τ ^ 2) + S2 * M * lam ^ 4 / n ^ 2) :=
      mul_nonneg (by positivity) (add_nonneg t3 t4)
    rw [hB]; exact add_nonneg t5 t6
  have hEG : 0 ≤ exp (2 * L₀) * G := mul_nonneg (exp_pos _).le hG0
  have swapA : ∑ l, ∑ k, wt k * (∫ x, (blockAverage I
      (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample (Q l) n) ≤
      (∑ k, wt k) * (p * B) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sumA k) (hwt k)
  have swapG : ∑ l, ∑ j, wt' j * (∫ x, blockAverage I (g j) x ∂sample (Q l) n) ≤
      (∑ j, wt' j) * (p * (exp (2 * L₀) * G)) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sumG j) (hwt' j)
  have total : ∑ l, (∫ x, W2Width P L2 wt f wt' g I x ∂sample (Q l) n) ≤
      p * (L2 * Wt * B + L2 / n * (Wt' * (exp (2 * L₀) * G))) := by
    have a1 := mul_le_mul_of_nonneg_left swapA hL2
    have a2 := mul_le_mul_of_nonneg_left swapG (by positivity : (0 : ℝ) ≤ L2 / n)
    have b1 : (∑ k, wt k) * (p * B) ≤ Wt * (p * B) :=
      mul_le_mul_of_nonneg_right hWt (mul_nonneg hp.le hB0)
    have b2 : (∑ j, wt' j) * (p * (exp (2 * L₀) * G)) ≤ Wt' * (p * (exp (2 * L₀) * G)) :=
      mul_le_mul_of_nonneg_right hWt' (mul_nonneg hp.le hEG)
    have c1 := mul_le_mul_of_nonneg_left b1 hL2
    have c2 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ L2 / n)
    calc _ = ∑ l, (L2 * ∑ k, wt k * (∫ x, (blockAverage I
          (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample (Q l) n) +
          L2 / n * ∑ j, wt' j * ∫ x, blockAverage I (g j) x ∂sample (Q l) n) :=
          Finset.sum_congr rfl fun l _ => perl l
      _ = L2 * ∑ l, ∑ k, wt k * (∫ x, (blockAverage I
          (fun y => f k y - ∫ z, f k z ∂(P : Measure (Vec p))) x) ^ 2 ∂sample (Q l) n) +
          L2 / n * ∑ l, ∑ j, wt' j * ∫ x, blockAverage I (g j) x ∂sample (Q l) n := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ L2 * (Wt * (p * B)) + L2 / n * (Wt' * (p * (exp (2 * L₀) * G))) :=
          add_le_add (a1.trans c1) (a2.trans c2)
      _ = _ := by ring
  rw [div_le_iff₀ hp]
  linarith

end W2

/-! ## The rate `O(D²/n)` -/

theorem log_cube_le {p : ℕ} [NeZero p] : (1 + log p) ^ 3 ≤ 27 * exp 1 * p := by
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hx : 0 < exp 1 * p := by positivity
  have e1 : 1 + log p = log (exp 1 * p) := by
    rw [log_mul (exp_pos 1).ne' (by positivity), log_exp]
  rw [e1]
  have h0 : 0 ≤ log (exp 1 * p) := by
    apply log_nonneg
    have : (1 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    nlinarith
  have hl := log_le_rpow_div hx.le (by norm_num : (0 : ℝ) < 1 / 3)
  have hl' : log (exp 1 * p) ≤ 3 * (exp 1 * p) ^ (1 / 3 : ℝ) := by
    rw [div_div_eq_mul_div, div_one] at hl
    linarith [hl]
  have hc : ((exp 1 * p) ^ (1 / 3 : ℝ)) ^ 3 = exp 1 * p := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num
  calc log (exp 1 * p) ^ 3 ≤ (3 * (exp 1 * p) ^ (1 / 3 : ℝ)) ^ 3 :=
        pow_le_pow_left₀ h0 hl' 3
    _ = 27 * ((exp 1 * p) ^ (1 / 3 : ℝ)) ^ 3 := by ring
    _ = 27 * exp 1 * p := by rw [hc]; ring

/-- The arithmetic behind the `O(D²/n)` rate of the witness-averaged (W2) expectation. -/
theorem W2_rate_algebra {Lp D2 n p K S2 M τ G Wt Wt' E2 : ℝ} (hn : 0 < n) (hp : 0 < p)
    (h1 : 1 ≤ Lp) (hLD : Lp ^ 2 ≤ D2) (hcube : Lp ^ 3 ≤ 27 * exp 1 * p) (hτ : 0 < τ)
    (hτ2 : Lp ≤ τ ^ 2) (hLn : Lp ^ 2 ≤ n) (hE0 : 0 ≤ E2) (hE2 : E2 ≤ exp 2) (hK : 0 ≤ K)
    (hS : 0 ≤ S2) (hM : 0 ≤ M) (hG : 0 ≤ G) (hWt : 0 ≤ Wt) (hWt' : 0 ≤ Wt') :
    Lp ^ 2 * Wt * (2 * E2 * S2 / n + 4 * E2 * (Lp / n * (2 * K * S2 / p +
        2 * S2 * M / τ ^ 2) + S2 * M * Lp ^ 2 / n ^ 2)) + Lp ^ 2 / n * (Wt' * (E2 * G))
      ≤ (Wt * exp 2 * S2 * (2 + 216 * exp 1 * K + 12 * M) + Wt' * exp 2 * G) * (D2 / n) := by
  have hD1 : 1 ≤ D2 := by nlinarith
  have hτ2p : 0 < τ ^ 2 := by positivity
  have he : 0 < exp (1 : ℝ) := exp_pos 1
  have c : Lp ^ 2 * E2 ≤ D2 * exp 2 := mul_le_mul hLD hE2 hE0 (by linarith)
  have q1 : Lp ^ 2 * (2 * E2 * S2) ≤ 2 * exp 2 * S2 * D2 := by
    calc Lp ^ 2 * (2 * E2 * S2) = (2 * S2) * (Lp ^ 2 * E2) := by ring
      _ ≤ (2 * S2) * (D2 * exp 2) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by ring
  have q2 : Lp ^ 2 * (4 * E2 * (Lp * (2 * K * S2 / p))) ≤
      216 * exp 1 * K * exp 2 * S2 * D2 := by
    have a : Lp ^ 3 / p ≤ 27 * exp 1 := by rw [div_le_iff₀ hp]; linarith
    have b : Lp ^ 2 * (4 * E2 * (Lp * (2 * K * S2 / p))) =
        (8 * K * S2) * (E2 * (Lp ^ 3 / p)) := by field_simp; ring
    have d : E2 * (Lp ^ 3 / p) ≤ exp 2 * (27 * exp 1) :=
      mul_le_mul hE2 a (div_nonneg (by positivity) hp.le) (exp_pos _).le
    have e : (0 : ℝ) ≤ 216 * exp 1 * K * exp 2 * S2 :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 216) he.le)
        hK) (exp_pos (2:ℝ)).le) hS
    calc _ = (8 * K * S2) * (E2 * (Lp ^ 3 / p)) := b
      _ ≤ (8 * K * S2) * (exp 2 * (27 * exp 1)) :=
          mul_le_mul_of_nonneg_left d (mul_nonneg (mul_nonneg (by norm_num) hK) hS)
      _ = 216 * exp 1 * K * exp 2 * S2 * 1 := by ring
      _ ≤ 216 * exp 1 * K * exp 2 * S2 * D2 := mul_le_mul_of_nonneg_left hD1 e
  have q3 : Lp ^ 2 * (4 * E2 * (Lp * (2 * S2 * M / τ ^ 2))) ≤ 8 * exp 2 * S2 * M * D2 := by
    have a : Lp / τ ^ 2 ≤ 1 := by rw [div_le_one hτ2p]; exact hτ2
    have b : Lp ^ 2 * (4 * E2 * (Lp * (2 * S2 * M / τ ^ 2))) =
        (8 * S2 * M) * (Lp ^ 2 * E2) * (Lp / τ ^ 2) := by field_simp; ring
    have f0 : 0 ≤ (8 * S2 * M) * (Lp ^ 2 * E2) := by positivity
    calc _ = (8 * S2 * M) * (Lp ^ 2 * E2) * (Lp / τ ^ 2) := b
      _ ≤ (8 * S2 * M) * (Lp ^ 2 * E2) := mul_le_of_le_one_right f0 a
      _ ≤ (8 * S2 * M) * (D2 * exp 2) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by ring
  have q4 : Lp ^ 2 * (4 * E2 * (S2 * M * Lp ^ 2 / n)) ≤ 4 * exp 2 * S2 * M * D2 := by
    have a : Lp ^ 2 / n ≤ 1 := by rw [div_le_one hn]; exact hLn
    have b : Lp ^ 2 * (4 * E2 * (S2 * M * Lp ^ 2 / n)) =
        (4 * S2 * M) * (Lp ^ 2 * E2) * (Lp ^ 2 / n) := by field_simp; ring
    have f0 : 0 ≤ (4 * S2 * M) * (Lp ^ 2 * E2) := by positivity
    calc _ = (4 * S2 * M) * (Lp ^ 2 * E2) * (Lp ^ 2 / n) := b
      _ ≤ (4 * S2 * M) * (Lp ^ 2 * E2) := mul_le_of_le_one_right f0 a
      _ ≤ (4 * S2 * M) * (D2 * exp 2) := mul_le_mul_of_nonneg_left c (by positivity)
      _ = _ := by ring
  have q5 : Lp ^ 2 * (Wt' * (E2 * G)) ≤ Wt' * exp 2 * G * D2 := by
    calc Lp ^ 2 * (Wt' * (E2 * G)) = (Lp ^ 2 * E2) * (Wt' * G) := by ring
      _ ≤ (D2 * exp 2) * (Wt' * G) := mul_le_mul_of_nonneg_right c (mul_nonneg hWt' hG)
      _ = _ := by ring
  have X : Lp ^ 2 * (2 * E2 * S2 / n + 4 * E2 * (Lp / n * (2 * K * S2 / p +
        2 * S2 * M / τ ^ 2) + S2 * M * Lp ^ 2 / n ^ 2)) =
      (Lp ^ 2 * (2 * E2 * S2) + Lp ^ 2 * (4 * E2 * (Lp * (2 * K * S2 / p))) +
        Lp ^ 2 * (4 * E2 * (Lp * (2 * S2 * M / τ ^ 2))) +
        Lp ^ 2 * (4 * E2 * (S2 * M * Lp ^ 2 / n))) / n := by
    field_simp; ring
  have Y : Lp ^ 2 * (2 * E2 * S2 / n + 4 * E2 * (Lp / n * (2 * K * S2 / p +
        2 * S2 * M / τ ^ 2) + S2 * M * Lp ^ 2 / n ^ 2)) ≤
      exp 2 * S2 * (2 + 216 * exp 1 * K + 12 * M) * (D2 / n) := by
    rw [X, show exp 2 * S2 * (2 + 216 * exp 1 * K + 12 * M) * (D2 / n) =
      (exp 2 * S2 * (2 + 216 * exp 1 * K + 12 * M) * D2) / n by ring]
    apply div_le_div_of_nonneg_right _ hn.le
    linarith
  have Z : Lp ^ 2 / n * (Wt' * (E2 * G)) ≤ Wt' * exp 2 * G * (D2 / n) := by
    rw [div_mul_eq_mul_div, mul_div_assoc']
    exact div_le_div_of_nonneg_right q5 hn.le
  have W := mul_le_mul_of_nonneg_left Y hWt
  calc _ = Wt * (Lp ^ 2 * (2 * E2 * S2 / n + 4 * E2 * (Lp / n * (2 * K * S2 / p +
        2 * S2 * M / τ ^ 2) + S2 * M * Lp ^ 2 / n ^ 2))) +
        Lp ^ 2 / n * (Wt' * (E2 * G)) := by ring
    _ ≤ Wt * (exp 2 * S2 * (2 + 216 * exp 1 * K + 12 * M) * (D2 / n)) +
        Wt' * exp 2 * G * (D2 / n) := add_le_add W Z
    _ = _ := by ring

section W2rate

variable {p m m' : ℕ} (P : ProbabilityMeasure (Vec p)) {V Gs : ℝ} (wt : Fin m → ℝ)
  (f : Fin m → Vec p → ℝ) (wt' : Fin m' → ℝ) (g : Fin m' → Vec p → ℝ)
  (fm : ∀ k, Measurable (f k)) (fb : ∀ k x, |f k x| ≤ V)
  (gm : ∀ j, Measurable (g j)) (g0 : ∀ j x, 0 ≤ g j x) (gb : ∀ j x, |g j x| ≤ Gs)

include fm fb gm g0 gb in
/-- **Lemma 8.13.1: the (W2) width costs `O(D²/n)` after averaging over the crossing
coordinate.** With `L = log(ep) = 1 + log p`, weight `L²` on the (W2) width, the tilts
`exp(a_l U_l)` with `|a_l| ≤ √L/√n` and `|a_l U_l| ≤ L₀ ≤ 1`, a truncation level with
`L ≤ τ²` and `L² ≤ n` (both hold in the band `p ≤ exp(n^β)`, `β < 1/3`, for `n` beyond a
constant, with `τ = c√(n/D)`), and row statistics with `E_P f_k² ≤ S₂`, `E_P g_j ≤ G`, the
witness-averaged tilted expectation is at most `C D²/n`, `D = log(enp)`, with
`C = (Σ wt) e² S₂ (2 + 216 e K + 12 M) + (Σ wt') e² G`.
The sup bounds `V`, `Gs` enter only through integrability: `C` does not depend on them. -/
theorem witness_averaged_W2_rate [NeZero p] {M κ K τ L₀ : ℝ} (data : dataClass P M κ K)
    (hK : 0 < K) (hτ : 0 < τ) {n : ℕ} [NeZero n]
    (a : Fin p → ℝ) (hL₀ : L₀ ≤ 1) (cap : ∀ l (x : Vec p), |a l * cut τ (x l)| ≤ L₀)
    (ha : ∀ l, |a l| ≤ √(1 + log p) / √(n : ℝ)) (I : Finset (Fin n)) (hI : I.card ≤ n)
    (hτ2 : 1 + log p ≤ τ ^ 2) (hLn : (1 + log p) ^ 2 ≤ n)
    {Wt Wt' G S2 : ℝ} (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j)
    (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) :
    (∑ l, ∫ x, W2Width P ((1 + log p) ^ 2) wt f wt' g I x
        ∂sample (rowTilt P (fun x => a l * cut τ (x l))
          (measurable_const.mul ((cut_measurable τ).comp (measurable_pi_apply l))) (cap l)) n) / p
      ≤ (Wt * exp 2 * S2 * (2 + 216 * exp 1 * K + 12 * M) + Wt' * exp 2 * G) *
        (logSize n p ^ 2 / n) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have hM0 : 0 ≤ M := le_trans (integral_nonneg fun _ => by positivity)
    ((data.1 (0 : Fin p)).2.2.2 : (∫ x, x 0 ^ 4 ∂(P : Measure (Vec p))) ≤ M)
  set Lp := 1 + log (p : ℝ) with hLp
  have h1 : 1 ≤ Lp := by have := log_nonneg hp1; linarith
  have hLD : Lp ^ 2 ≤ logSize n p ^ 2 := by
    have : Lp ≤ logSize n p := by
      unfold logSize; have := log_nonneg hn1; linarith
    exact pow_le_pow_left₀ (by linarith) this 2
  have hWt0 : 0 ≤ Wt := le_trans (Finset.sum_nonneg fun k _ => hwt k) hWt
  have hWt'0 : 0 ≤ Wt' := le_trans (Finset.sum_nonneg fun j _ => hwt' j) hWt'
  have hl2 : √Lp ^ 2 = Lp := Real.sq_sqrt (by linarith)
  have hl4 : √Lp ^ 4 = Lp ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hl2]
  have base := witness_averaged_W2 P wt f wt' g fm fb gm g0 gb (L2 := Lp ^ 2) data hK hτ a hL₀
    cap ha I hI (sq_nonneg Lp) hwt hwt' hWt hWt' hS hS0 hG hG0
  rw [hl2, hl4] at base
  refine base.trans ?_
  have hE2 : exp (2 * L₀) ≤ exp 2 := exp_le_exp.mpr (by linarith)
  exact W2_rate_algebra hn hp h1 hLD log_cube_le hτ hτ2 hLn (exp_pos _).le hE2 hK.le hS0 hM0 hG0
    hWt0 hWt'0

include fm fb gm g0 gb in
/-- **`gate_fail` for (W2) at rate `D²/n`, uniform constant.** Under the original law, with
weight `L² = (1 + log p)²`, the fixed-margin gate `{W2 < m₀}` fails with probability at most
`((Wt S₂ + Wt' G)/m₀) · D²/n`, `D = log(enp)`; the constant depends only on the weights,
`S₂`, `G` and `m₀`. -/
theorem gate_fail_W2_rate {n : ℕ} [NeZero n] [NeZero p] (I : Finset (Fin n)) {Wt Wt' G S2 m₀ : ℝ}
    (hwt : ∀ k, 0 ≤ wt k) (hwt' : ∀ j, 0 ≤ wt' j) (hWt : ∑ k, wt k ≤ Wt) (hWt' : ∑ j, wt' j ≤ Wt')
    (hS : ∀ k, (∫ y, f k y ^ 2 ∂(P : Measure (Vec p))) ≤ S2) (hS0 : 0 ≤ S2)
    (hG : ∀ j, (∫ y, g j y ∂(P : Measure (Vec p))) ≤ G) (hG0 : 0 ≤ G) (hm₀ : 0 < m₀) :
    (sample P n).real {x | W2Width P ((1 + log p) ^ 2) wt f wt' g I x < m₀}ᶜ ≤
      (Wt * S2 + Wt' * G) / m₀ * (logSize n p ^ 2 / n) := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have h0 : 0 ≤ 1 + log (p : ℝ) := by have := log_nonneg hp1; linarith
  have hLD : (1 + log (p : ℝ)) ^ 2 ≤ logSize n p ^ 2 := by
    have : 1 + log (p : ℝ) ≤ logSize n p := by
      unfold logSize; have := log_nonneg hn1; linarith
    exact pow_le_pow_left₀ h0 this 2
  exact gate_fail_W2 P wt f wt' g fm fb gm g0 gb I (sq_nonneg _) hLD hS hS0 hwt hwt' hWt hWt'
    hG hG0 hm₀

end W2rate

end Section813
end OrdinaryWildThreeHalves
