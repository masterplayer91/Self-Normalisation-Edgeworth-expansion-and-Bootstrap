/-
  §8.12, Hermite orthogonality for the Edgeworth corrections.
  * `gauss_moment`: `E G^m` for `m ≤ 5` (`1, 0, 1, 0, 3, 0`);
  * `he_orth`: `E[He_a(G) G^m] = 0` for `m < a ≤ 3`;
  * `hermite_taylor_bound`: for a row weight `q = He_a(G) He_b(Z)` with `a + b = 3` and `g` with a
    third-order Taylor bound `|g(u) - g₀ - g₁u - g₂u²/2| ≤ M|u|³/6`,
    `|E[q g(αG + βZ)]| ≤ (M/6) E[|q| |αG + βZ|³]`.
  This is the mechanism by which a row of the Edgeworth weight costs `|c_i|³` rather than `|c_i|⁰`.
-/
import SelfNormalized.Section812Slope

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

def gaussQ : ℕ → ℂ → ℂ
  | 4 => fun z => 3 + 6 * z ^ 2 + z ^ 4
  | 5 => fun z => 15 * z + 10 * z ^ 3 + z ^ 5
  | k => gaussP k

theorem iteratedDeriv_gaussE5 (k : ℕ) (hk : k ≤ 5) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (z ^ 2 / 2)) =
      fun z => gaussQ k z * Complex.exp (z ^ 2 / 2) := by
  have he : ∀ z : ℂ, HasDerivAt (fun z : ℂ => Complex.exp (z ^ 2 / 2))
      (z * Complex.exp (z ^ 2 / 2)) z := fun z => by
    have := ((hasDerivAt_pow 2 z).div_const 2).cexp
    convert this using 1; push_cast; ring
  induction k with
  | zero => funext z; simp [gaussQ, gaussP]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext z
    have hk' : k ≤ 4 := by omega
    interval_cases k
    · simp only [gaussQ, gaussP]
      convert (he z).const_mul (1 : ℂ) |>.deriv using 1 <;> simp
    · simp only [gaussQ, gaussP]
      convert ((hasDerivAt_id z).mul (he z)).deriv using 1; simp; ring
    · simp only [gaussQ, gaussP]
      convert (((hasDerivAt_pow 2 z).const_add 1).mul (he z)).deriv using 1; simp; ring
    · simp only [gaussQ, gaussP]
      have h1 := (((hasDerivAt_id z).const_mul 3).add (hasDerivAt_pow 3 z)).mul (he z)
      convert h1.deriv using 1; push_cast; simp; ring
    · simp only [gaussQ]
      have h1 := (((hasDerivAt_pow 2 z).const_mul 6).const_add 3 |>.add (hasDerivAt_pow 4 z)).mul (he z)
      convert h1.deriv using 1; push_cast; simp; ring

theorem gauss_moment_c (k : ℕ) (hk : k ≤ 5) :
    ∫ x, (x : ℂ) ^ k ∂(gaussianReal 0 1) = gaussQ k 0 := by
  have hz : (0 : ℂ).re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [gauss_integrableExpSet, interior_univ]; exact Set.mem_univ _
  have := iteratedDeriv_complexMGF hz k
  rw [complexMGF_gauss_eq, iteratedDeriv_gaussE5 k hk] at this
  simpa using this.symm

theorem gauss_pow_integrable (m : ℕ) : Integrable (fun x : ℝ => x ^ m) (gaussianReal 0 1) := by
  have := (gauss_pow_exp_integrable m 0).re
  refine this.congr (ae_of_all _ fun x => ?_)
  simp [← Complex.ofReal_pow]

theorem gauss_moment (k : ℕ) (hk : k ≤ 5) :
    ∫ x, x ^ k ∂(gaussianReal 0 1) = (gaussQ k 0).re := by
  have h : ((∫ x, x ^ k ∂(gaussianReal 0 1) : ℝ) : ℂ) = ∫ x, (x : ℂ) ^ k ∂(gaussianReal 0 1) := by
    rw [← integral_complex_ofReal]; push_cast; rfl
  rw [← gauss_moment_c k hk, ← h, Complex.ofReal_re]

theorem he_pow_integrable (a m : ℕ) :
    Integrable (fun x : ℝ => he a x * x ^ m) (gaussianReal 0 1) := by
  rcases a with _ | _ | _ | _ | a <;> simp only [he]
  · simpa using gauss_pow_integrable m
  · exact (gauss_pow_integrable (m + 1)).congr (ae_of_all _ fun x => by simp; ring)
  · exact ((gauss_pow_integrable (m + 2)).sub (gauss_pow_integrable m)).congr
      (ae_of_all _ fun x => by simp; ring)
  · exact ((gauss_pow_integrable (m + 3)).sub ((gauss_pow_integrable (m + 1)).const_mul 3)).congr
      (ae_of_all _ fun x => by simp; ring)
  · simp

theorem he_orth (a m : ℕ) (ha : a ≤ 3) (hm : m < a) :
    ∫ x, he a x * x ^ m ∂(gaussianReal 0 1) = 0 := by
  interval_cases a <;> interval_cases m <;> simp only [he]
  · simpa [gaussQ, gaussP] using gauss_moment 1 (by norm_num)
  · rw [show (fun x : ℝ => (x ^ 2 - 1) * x ^ 0) = fun x => x ^ 2 - 1 from funext fun x => by ring,
      integral_sub (gauss_pow_integrable 2) (integrable_const 1), gauss_moment 2 (by norm_num)]
    simp [gaussQ, gaussP]
  · rw [show (fun x : ℝ => (x ^ 2 - 1) * x ^ 1) = fun x => x ^ 3 - x ^ 1 from
      funext fun x => by ring,
      integral_sub (gauss_pow_integrable 3) (gauss_pow_integrable 1), gauss_moment 3 (by norm_num),
      gauss_moment 1 (by norm_num)]
    simp [gaussQ, gaussP]
  · rw [show (fun x : ℝ => (x ^ 3 - 3 * x) * x ^ 0) = fun x => x ^ 3 - 3 * x ^ 1 from
      funext fun x => by ring,
      integral_sub (gauss_pow_integrable 3) ((gauss_pow_integrable 1).const_mul 3),
      integral_const_mul, gauss_moment 3 (by norm_num), gauss_moment 1 (by norm_num)]
    simp [gaussQ, gaussP]
  · rw [show (fun x : ℝ => (x ^ 3 - 3 * x) * x ^ 1) = fun x => x ^ 4 - 3 * x ^ 2 from
      funext fun x => by ring,
      integral_sub (gauss_pow_integrable 4) ((gauss_pow_integrable 2).const_mul 3),
      integral_const_mul, gauss_moment 4 (by norm_num), gauss_moment 2 (by norm_num)]
    norm_num [gaussQ, gaussP]
  · rw [show (fun x : ℝ => (x ^ 3 - 3 * x) * x ^ 2) = fun x => x ^ 5 - 3 * x ^ 3 from
      funext fun x => by ring,
      integral_sub (gauss_pow_integrable 5) ((gauss_pow_integrable 3).const_mul 3),
      integral_const_mul, gauss_moment 5 (by norm_num), gauss_moment 3 (by norm_num)]
    simp [gaussQ, gaussP]

theorem he_mono_integral (a b m l : ℕ) (ha : a ≤ 3) (hb : b ≤ 3) (h : m < a ∨ l < b) :
    ∫ q : ℝ × ℝ, he a q.1 * he b q.2 * (q.1 ^ m * q.2 ^ l)
      ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) = 0 := by
  have e : (fun q : ℝ × ℝ => he a q.1 * he b q.2 * (q.1 ^ m * q.2 ^ l)) =
      fun q => (he a q.1 * q.1 ^ m) * (he b q.2 * q.2 ^ l) := funext fun q => by ring
  rw [e, integral_prod_mul (fun x => he a x * x ^ m) (fun y => he b y * y ^ l)]
  rcases h with h | h
  · rw [he_orth a m ha h, zero_mul]
  · rw [he_orth b l hb h, mul_zero]

theorem he_mono_integrable (a b m l : ℕ) :
    Integrable (fun q : ℝ × ℝ => he a q.1 * he b q.2 * (q.1 ^ m * q.2 ^ l))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  ((he_pow_integrable a m).mul_prod (he_pow_integrable b l)).congr
    (ae_of_all _ fun q => by simp only; ring)

/-- **Hermite–Taylor bound** for one row of the Edgeworth weight. -/
theorem hermite_taylor_bound (a b : ℕ) (hab : a + b = 3) (g : ℝ → ℝ) (hg : Measurable g)
    {K : ℝ} (hgK : ∀ u, |g u| ≤ K) (g0 g1 g2 M α β : ℝ)
    (hT : ∀ u, |g u - (g0 + g1 * u + g2 * u ^ 2 / 2)| ≤ M * |u| ^ 3 / 6) :
    |∫ q : ℝ × ℝ, he a q.1 * he b q.2 * g (α * q.1 + β * q.2)
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      M / 6 * ∫ q : ℝ × ℝ, |he a q.1 * he b q.2| * |α * q.1 + β * q.2| ^ 3
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  set Q : ℝ × ℝ → ℝ := fun q => he a q.1 * he b q.2
  set u : ℝ × ℝ → ℝ := fun q => α * q.1 + β * q.2
  have Qm : Measurable Q := ((he_measurable a).comp measurable_fst).mul
    ((he_measurable b).comp measurable_snd)
  have um : Measurable u := by simp only [u]; fun_prop
  have mono : ∀ m l, m + l ≤ 2 → ∫ q, Q q * (q.1 ^ m * q.2 ^ l) ∂μ = 0 := fun m l hml =>
    he_mono_integral a b m l ha hb (by omega)
  have mi : ∀ m l, Integrable (fun q : ℝ × ℝ => Q q * (q.1 ^ m * q.2 ^ l)) μ := fun m l =>
    he_mono_integrable a b m l
  have hQi : Integrable Q μ := (mi 0 0).congr (ae_of_all _ fun q => by simp)
  -- the quadratic Taylor polynomial integrates to zero against Q
  have hP : ∫ q, Q q * (g0 + g1 * u q + g2 * u q ^ 2 / 2) ∂μ = 0 := by
    have e : (fun q => Q q * (g0 + g1 * u q + g2 * u q ^ 2 / 2)) = fun q =>
        g0 * (Q q * (q.1 ^ 0 * q.2 ^ 0)) + (g1 * α) * (Q q * (q.1 ^ 1 * q.2 ^ 0)) +
        (g1 * β) * (Q q * (q.1 ^ 0 * q.2 ^ 1)) + (g2 * α ^ 2 / 2) * (Q q * (q.1 ^ 2 * q.2 ^ 0)) +
        (g2 * α * β) * (Q q * (q.1 ^ 1 * q.2 ^ 1)) + (g2 * β ^ 2 / 2) * (Q q * (q.1 ^ 0 * q.2 ^ 2)) :=
      funext fun q => by simp only [u]; ring
    rw [e, integral_add (by fun_prop) ((mi 0 2).const_mul _),
      integral_add (by fun_prop) ((mi 1 1).const_mul _),
      integral_add (by fun_prop) ((mi 2 0).const_mul _),
      integral_add (by fun_prop) ((mi 0 1).const_mul _),
      integral_add ((mi 0 0).const_mul _) ((mi 1 0).const_mul _)]
    simp only [integral_const_mul, mono 0 0 (by norm_num), mono 1 0 (by norm_num),
      mono 0 1 (by norm_num), mono 2 0 (by norm_num), mono 1 1 (by norm_num),
      mono 0 2 (by norm_num), mul_zero, add_zero]
  have hPi : Integrable (fun q => Q q * (g0 + g1 * u q + g2 * u q ^ 2 / 2)) μ := by
    have e : (fun q => Q q * (g0 + g1 * u q + g2 * u q ^ 2 / 2)) = fun q =>
        g0 * (Q q * (q.1 ^ 0 * q.2 ^ 0)) + (g1 * α) * (Q q * (q.1 ^ 1 * q.2 ^ 0)) +
        (g1 * β) * (Q q * (q.1 ^ 0 * q.2 ^ 1)) + (g2 * α ^ 2 / 2) * (Q q * (q.1 ^ 2 * q.2 ^ 0)) +
        (g2 * α * β) * (Q q * (q.1 ^ 1 * q.2 ^ 1)) + (g2 * β ^ 2 / 2) * (Q q * (q.1 ^ 0 * q.2 ^ 2)) :=
      funext fun q => by simp only [u]; ring
    rw [e]
    exact (((((mi 0 0).const_mul _).add ((mi 1 0).const_mul _)).add ((mi 0 1).const_mul _)).add
      ((mi 2 0).const_mul _) |>.add ((mi 1 1).const_mul _)).add ((mi 0 2).const_mul _)
  have hGi : Integrable (fun q => Q q * g (u q)) μ :=
    (hQi.norm.const_mul K).mono' (Qm.mul (hg.comp um)).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hgK _) (abs_nonneg _))
  -- the cubic bound is integrable
  have hBi : Integrable (fun q => |Q q| * |u q| ^ 3) μ := by
    have b1 : Integrable (fun q : ℝ × ℝ => 4 * |α| ^ 3 * (|he a q.1 * q.1 ^ 3| * |he b q.2|) +
        4 * |β| ^ 3 * (|he a q.1| * |he b q.2 * q.2 ^ 3|)) μ :=
      ((((he_pow_integrable a 3).norm.mul_prod (he_pow_integrable b 0).norm).congr
        (ae_of_all _ fun q => by simp only [Real.norm_eq_abs, pow_zero, mul_one])).const_mul _).add
        ((((he_pow_integrable a 0).norm.mul_prod (he_pow_integrable b 3).norm).congr
          (ae_of_all _ fun q => by simp only [Real.norm_eq_abs, pow_zero, mul_one])).const_mul _)
    refine b1.mono' ((Qm.abs).mul (um.abs.pow_const 3)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hu : |u q| ≤ |α| * |q.1| + |β| * |q.2| := by
      simp only [u]; refine (abs_add _ _).trans (le_of_eq ?_); rw [abs_mul, abs_mul]
    have hu3 : |u q| ^ 3 ≤ 4 * (|α| ^ 3 * |q.1| ^ 3 + |β| ^ 3 * |q.2| ^ 3) := by
      have h0 : 0 ≤ |α| * |q.1| := by positivity
      have h1 : 0 ≤ |β| * |q.2| := by positivity
      calc |u q| ^ 3 ≤ (|α| * |q.1| + |β| * |q.2|) ^ 3 :=
            pow_le_pow_left₀ (abs_nonneg _) hu 3
        _ ≤ 4 * ((|α| * |q.1|) ^ 3 + (|β| * |q.2|) ^ 3) := by
            nlinarith [sq_nonneg (|α| * |q.1| - |β| * |q.2|), mul_nonneg h0 h1,
              mul_nonneg (mul_nonneg h0 h1) (add_nonneg h0 h1)]
        _ = _ := by ring
    have hQ0 : 0 ≤ |Q q| := abs_nonneg _
    calc |Q q| * |u q| ^ 3 ≤ |Q q| * (4 * (|α| ^ 3 * |q.1| ^ 3 + |β| ^ 3 * |q.2| ^ 3)) :=
          mul_le_mul_of_nonneg_left hu3 hQ0
      _ = _ := by
          simp only [Q, abs_mul, abs_pow]; ring
  have key : ∫ q, Q q * g (u q) ∂μ =
      ∫ q, Q q * (g (u q) - (g0 + g1 * u q + g2 * u q ^ 2 / 2)) ∂μ := by
    have e : (fun q => Q q * (g (u q) - (g0 + g1 * u q + g2 * u q ^ 2 / 2))) =
        fun q => Q q * g (u q) - Q q * (g0 + g1 * u q + g2 * u q ^ 2 / 2) :=
      funext fun q => by ring
    rw [e, integral_sub hGi hPi, hP, sub_zero]
  show |∫ q, Q q * g (u q) ∂μ| ≤ M / 6 * ∫ q, |Q q| * |u q| ^ 3 ∂μ
  rw [key, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun q => abs_nonneg _) (hBi.const_mul _) (ae_of_all _ fun q => ?_))
  simp only
  rw [abs_mul]
  calc |Q q| * |g (u q) - (g0 + g1 * u q + g2 * u q ^ 2 / 2)| ≤ |Q q| * (M * |u q| ^ 3 / 6) :=
        mul_le_mul_of_nonneg_left (hT _) (abs_nonneg _)
    _ = M / 6 * (|Q q| * |u q| ^ 3) := by ring

/-- **Two-variable Hermite–Taylor bound**: a cubic Hermite row weight against any `h(G,Z)` with a
quadratic Taylor polynomial and cubic remainder `M(|G|+|Z|)³` costs `M E[|q|(|G|+|Z|)³]`. -/
theorem hermite_taylor_bound2 (a b : ℕ) (hab : a + b = 3) (h : ℝ × ℝ → ℝ) (hm : Measurable h)
    {K : ℝ} (hK : ∀ q, |h q| ≤ K) (c00 c10 c01 c20 c11 c02 M : ℝ)
    (hT : ∀ q : ℝ × ℝ, |h q - (c00 + c10 * q.1 + c01 * q.2 + c20 * q.1 ^ 2 + c11 * (q.1 * q.2) +
      c02 * q.2 ^ 2)| ≤ M * (|q.1| + |q.2|) ^ 3) :
    |∫ q : ℝ × ℝ, he a q.1 * he b q.2 * h q ∂((gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      M * ∫ q : ℝ × ℝ, |he a q.1 * he b q.2| * (|q.1| + |q.2|) ^ 3
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set μ := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have ha : a ≤ 3 := by omega
  have hb : b ≤ 3 := by omega
  set Q : ℝ × ℝ → ℝ := fun q => he a q.1 * he b q.2
  have Qm : Measurable Q := ((he_measurable a).comp measurable_fst).mul
    ((he_measurable b).comp measurable_snd)
  have mono : ∀ m l, m + l ≤ 2 → ∫ q, Q q * (q.1 ^ m * q.2 ^ l) ∂μ = 0 := fun m l hml =>
    he_mono_integral a b m l ha hb (by omega)
  have mi : ∀ m l, Integrable (fun q : ℝ × ℝ => Q q * (q.1 ^ m * q.2 ^ l)) μ := fun m l =>
    he_mono_integrable a b m l
  have hQi : Integrable Q μ := (mi 0 0).congr (ae_of_all _ fun q => by simp)
  set P : ℝ × ℝ → ℝ := fun q => c00 + c10 * q.1 + c01 * q.2 + c20 * q.1 ^ 2 + c11 * (q.1 * q.2) +
    c02 * q.2 ^ 2
  have e : (fun q => Q q * P q) = fun q =>
      c00 * (Q q * (q.1 ^ 0 * q.2 ^ 0)) + c10 * (Q q * (q.1 ^ 1 * q.2 ^ 0)) +
      c01 * (Q q * (q.1 ^ 0 * q.2 ^ 1)) + c20 * (Q q * (q.1 ^ 2 * q.2 ^ 0)) +
      c11 * (Q q * (q.1 ^ 1 * q.2 ^ 1)) + c02 * (Q q * (q.1 ^ 0 * q.2 ^ 2)) :=
    funext fun q => by simp only [P]; ring
  have hPi : Integrable (fun q => Q q * P q) μ := by
    rw [e]
    exact (((((mi 0 0).const_mul _).add ((mi 1 0).const_mul _)).add ((mi 0 1).const_mul _)).add
      ((mi 2 0).const_mul _) |>.add ((mi 1 1).const_mul _)).add ((mi 0 2).const_mul _)
  have hP : ∫ q, Q q * P q ∂μ = 0 := by
    rw [e, integral_add (by fun_prop) ((mi 0 2).const_mul _),
      integral_add (by fun_prop) ((mi 1 1).const_mul _),
      integral_add (by fun_prop) ((mi 2 0).const_mul _),
      integral_add (by fun_prop) ((mi 0 1).const_mul _),
      integral_add ((mi 0 0).const_mul _) ((mi 1 0).const_mul _)]
    simp only [integral_const_mul, mono 0 0 (by norm_num), mono 1 0 (by norm_num),
      mono 0 1 (by norm_num), mono 2 0 (by norm_num), mono 1 1 (by norm_num),
      mono 0 2 (by norm_num), mul_zero, add_zero]
  have hGi : Integrable (fun q => Q q * h q) μ :=
    (hQi.norm.const_mul K).mono' (Qm.mul hm).aestronglyMeasurable
      (ae_of_all _ fun q => by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm K]
        exact mul_le_mul_of_nonneg_left (hK _) (abs_nonneg _))
  have hBi : Integrable (fun q => |Q q| * (|q.1| + |q.2|) ^ 3) μ := by
    have b1 : Integrable (fun q : ℝ × ℝ => 4 * (|he a q.1 * q.1 ^ 3| * |he b q.2|) +
        4 * (|he a q.1| * |he b q.2 * q.2 ^ 3|)) μ :=
      ((((he_pow_integrable a 3).norm.mul_prod (he_pow_integrable b 0).norm).congr
        (ae_of_all _ fun q => by simp only [Real.norm_eq_abs, pow_zero, mul_one])).const_mul _).add
        ((((he_pow_integrable a 0).norm.mul_prod (he_pow_integrable b 3).norm).congr
          (ae_of_all _ fun q => by simp only [Real.norm_eq_abs, pow_zero, mul_one])).const_mul _)
    refine b1.mono' ((Qm.abs).mul ((measurable_fst.abs.add measurable_snd.abs).pow_const 3)).aestronglyMeasurable
      (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h0 : 0 ≤ |q.1| := abs_nonneg _
    have h1 : 0 ≤ |q.2| := abs_nonneg _
    have hu3 : (|q.1| + |q.2|) ^ 3 ≤ 4 * (|q.1| ^ 3 + |q.2| ^ 3) := by
      nlinarith [sq_nonneg (|q.1| - |q.2|), mul_nonneg h0 h1, mul_nonneg (mul_nonneg h0 h1) (add_nonneg h0 h1)]
    calc |Q q| * (|q.1| + |q.2|) ^ 3 ≤ |Q q| * (4 * (|q.1| ^ 3 + |q.2| ^ 3)) :=
          mul_le_mul_of_nonneg_left hu3 (abs_nonneg _)
      _ = _ := by simp only [Q, abs_mul, abs_pow]; ring
  have key : ∫ q, Q q * h q ∂μ = ∫ q, Q q * (h q - P q) ∂μ := by
    have e2 : (fun q => Q q * (h q - P q)) = fun q => Q q * h q - Q q * P q :=
      funext fun q => by ring
    rw [e2, integral_sub hGi hPi, hP, sub_zero]
  show |∫ q, Q q * h q ∂μ| ≤ M * ∫ q, |Q q| * (|q.1| + |q.2|) ^ 3 ∂μ
  rw [key, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg
    (ae_of_all _ fun q => abs_nonneg _) (hBi.const_mul _) (ae_of_all _ fun q => ?_))
  simp only
  rw [abs_mul]
  calc |Q q| * |h q - P q| ≤ |Q q| * (M * (|q.1| + |q.2|) ^ 3) :=
        mul_le_mul_of_nonneg_left (hT _) (abs_nonneg _)
    _ = M * (|Q q| * (|q.1| + |q.2|) ^ 3) := by ring

end Section811
end OrdinaryWildThreeHalves
