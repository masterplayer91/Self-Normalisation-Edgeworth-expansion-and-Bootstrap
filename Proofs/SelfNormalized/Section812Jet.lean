/-
  §8.12, smoothness of the conditional orthant function.
  * `cdf_contDiff`, `cdf_iter_bound`: the standard normal CDF `Φ` is `C³` and
    `|Φ^{(m)}| ≤ 1` for `m ≤ 3`;
  * `factor_iter_bound`: `x ↦ Φ(c + L x)` has `‖D^m‖ ≤ ‖L‖^m`;
  * `prod_iter_bound`: a product of such factors has `‖D^m‖ ≤ (Σⱼ ‖Lⱼ‖)^m` (multinomial theorem).
-/
import SelfNormalized.Section812Hermite

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

open WildCountSupport.ScalarEdgeworth in
/-- The standard normal CDF used in Thm 4.1. -/
abbrev Φc : ℝ → ℝ := gaussianCdf

def gd0 (x : ℝ) : ℝ := (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2)
def gd1 (x : ℝ) : ℝ := -x * gd0 x
def gd2 (x : ℝ) : ℝ := (x ^ 2 - 1) * gd0 x

theorem gd0_contDiff : ContDiff ℝ 2 gd0 := by
  unfold gd0
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 2))

theorem gd0_hasDeriv (x : ℝ) : HasDerivAt gd0 (gd1 x) x := by
  unfold gd1 gd0
  have := ((hasDerivAt_pow 2 x).neg.div_const 2).exp.const_mul (√(2 * π))⁻¹
  convert this using 1; push_cast; ring

theorem gd1_hasDeriv (x : ℝ) : HasDerivAt gd1 (gd2 x) x := by
  have h := ((hasDerivAt_id x).neg).mul (gd0_hasDeriv x)
  have e : gd1 = fun y => -id y * gd0 y := funext fun y => rfl
  rw [e]; convert h using 1; simp [gd2, gd1]; ring

open WildCountSupport.ScalarEdgeworth in
theorem cdf_hasDeriv (x : ℝ) : HasDerivAt Φc (gd0 x) x := by
  have h := cdf_derivative x
  convert h using 1
  simp [gd0, density, gaussianPDFReal_def]

theorem deriv_cdf : deriv Φc = gd0 := funext fun x => (cdf_hasDeriv x).deriv
theorem deriv_gd0 : deriv gd0 = gd1 := funext fun x => (gd0_hasDeriv x).deriv
theorem deriv_gd1 : deriv gd1 = gd2 := funext fun x => (gd1_hasDeriv x).deriv

theorem iter_cdf_one : iteratedDeriv 1 Φc = gd0 := by rw [iteratedDeriv_one, deriv_cdf]
theorem iter_cdf_two : iteratedDeriv 2 Φc = gd1 := by
  rw [iteratedDeriv_succ, iter_cdf_one, deriv_gd0]
theorem iter_cdf_three : iteratedDeriv 3 Φc = gd2 := by
  rw [iteratedDeriv_succ, iter_cdf_two, deriv_gd1]

theorem cdf_contDiff : ContDiff ℝ 3 Φc := by
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (cdf_hasDeriv x).differentiableAt, by simp, ?_⟩
  rw [deriv_cdf]; exact gd0_contDiff

theorem sqrt_two_pi_ge : (2 : ℝ) ≤ √(2 * π) := by
  have h4 : √(4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  calc (2 : ℝ) = √4 := h4.symm
    _ ≤ √(2 * π) := Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])

theorem gd0_nonneg (x : ℝ) : 0 ≤ gd0 x := by unfold gd0; positivity

theorem gd0_le (x : ℝ) : gd0 x ≤ (1 / 2) * rexp (-x ^ 2 / 2) := by
  unfold gd0
  gcongr
  rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith [sqrt_two_pi_ge]

theorem exp_half_sq_ge (x : ℝ) : 1 + x ^ 2 / 2 ≤ rexp (x ^ 2 / 2) := by
  linarith [Real.add_one_le_exp (x ^ 2 / 2)]

theorem gd_mul_exp (x : ℝ) : rexp (-x ^ 2 / 2) * rexp (x ^ 2 / 2) = 1 := by
  rw [← Real.exp_add]; simp [neg_div]

theorem gd0_abs (x : ℝ) : |gd0 x| ≤ 1 := by
  rw [abs_of_nonneg (gd0_nonneg x)]
  have := gd0_le x
  have : rexp (-x ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg x])
  linarith

theorem gd1_abs (x : ℝ) : |gd1 x| ≤ 1 := by
  unfold gd1
  rw [abs_mul, abs_neg, abs_of_nonneg (gd0_nonneg x)]
  have h1 := gd0_le x
  have h2 := exp_half_sq_ge x
  have h3 := gd_mul_exp x
  have hx : |x| ≤ 1 + x ^ 2 / 2 := by
    cases abs_cases x <;> nlinarith [sq_nonneg (x - 1), sq_nonneg (x + 1)]
  have he : 0 < rexp (-x ^ 2 / 2) := Real.exp_pos _
  calc |x| * gd0 x ≤ rexp (x ^ 2 / 2) * ((1 / 2) * rexp (-x ^ 2 / 2)) :=
        mul_le_mul (hx.trans h2) h1 (gd0_nonneg x) (Real.exp_pos _).le
    _ ≤ 1 := by nlinarith

theorem gd2_abs (x : ℝ) : |gd2 x| ≤ 1 := by
  unfold gd2
  rw [abs_mul, abs_of_nonneg (gd0_nonneg x)]
  have h1 := gd0_le x
  have h2 := exp_half_sq_ge x
  have h3 := gd_mul_exp x
  have hx : |x ^ 2 - 1| ≤ 2 * (1 + x ^ 2 / 2) := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg x]
  calc |x ^ 2 - 1| * gd0 x ≤ (2 * rexp (x ^ 2 / 2)) * ((1 / 2) * rexp (-x ^ 2 / 2)) :=
        mul_le_mul (hx.trans (by linarith)) h1 (gd0_nonneg x) (by positivity)
    _ ≤ 1 := by nlinarith

open WildCountSupport.ScalarEdgeworth in
theorem cdf_abs (x : ℝ) : |Φc x| ≤ 1 := by
  rw [abs_le]; constructor
  · have : 0 ≤ Φc x := ENNReal.toReal_nonneg
    linarith
  · exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)

theorem cdf_iter_bound (m : ℕ) (hm : m ≤ 3) (x : ℝ) : |iteratedDeriv m Φc x| ≤ 1 := by
  interval_cases m
  · simpa using cdf_abs x
  · rw [iter_cdf_one]; exact gd0_abs x
  · rw [iter_cdf_two]; exact gd1_abs x
  · rw [iter_cdf_three]; exact gd2_abs x

section Factor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem factor_contDiff (c : ℝ) (L : E →L[ℝ] ℝ) : ContDiff ℝ 3 (fun y => Φc (c + L y)) :=
  (cdf_contDiff.comp (contDiff_const.add contDiff_id)).comp L.contDiff

theorem factor_iter_bound (c : ℝ) (L : E →L[ℝ] ℝ) (m : ℕ) (hm : m ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y => Φc (c + L y)) x‖ ≤ ‖L‖ ^ m := by
  have hg : ContDiff ℝ 3 (fun z : ℝ => Φc (c + z)) :=
    cdf_contDiff.comp (contDiff_const.add contDiff_id)
  have e : (fun y => Φc (c + L y)) = (fun z => Φc (c + z)) ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hg x (by exact_mod_cast hm)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv, prod_const,
    card_univ, Fintype.card_fin, Real.norm_eq_abs]
  calc |iteratedDeriv m Φc (c + L x)| * ‖L‖ ^ m ≤ 1 * ‖L‖ ^ m :=
        mul_le_mul_of_nonneg_right (cdf_iter_bound m hm _) (by positivity)
    _ = ‖L‖ ^ m := one_mul _

/-- Product rule bound: `‖D^n ∏ⱼ Φ(cⱼ + Lⱼ ·)‖ ≤ (Σⱼ ‖Lⱼ‖)^n` for `n ≤ 3`. -/
theorem prod_iter_bound {ι : Type*} [DecidableEq ι] (u : Finset ι) (c : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (n : ℕ) (hn : n ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ j ∈ u, Φc (c j + L j y)) x‖ ≤ (∑ j ∈ u, ‖L j‖) ^ n := by
  have hf : ∀ j ∈ u, ContDiff ℝ 3 (fun y => Φc (c j + L j y)) := fun j _ => factor_contDiff _ _
  refine (norm_iteratedFDeriv_prod_le (f := fun j y => Φc (c j + L j y)) hf (x := x) (n := n)
    (by exact_mod_cast hn)).trans ?_
  rw [Finset.sum_pow]
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.prod_multiset_map_count]
  have hsub : (p : Multiset ι).toFinset ⊆ u := fun a ha => by
    rw [Multiset.mem_toFinset] at ha
    exact Finset.mem_sym_iff.1 hp a ha
  have key : ∏ j ∈ u, ‖iteratedFDeriv ℝ (Multiset.count j (p : Multiset ι))
      (fun y => Φc (c j + L j y)) x‖ ≤ ∏ m ∈ u, ‖L m‖ ^ Multiset.count m (p : Multiset ι) := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    have hc : Multiset.count j (p : Multiset ι) ≤ 3 :=
      (Multiset.count_le_card _ _).trans (by simpa using hn)
    exact factor_iter_bound _ _ _ hc x
  refine key.trans (le_of_eq ?_)
  symm
  convert Finset.prod_subset hsub (f := fun m => ‖L m‖ ^ Multiset.count m (p : Multiset ι))
    (fun j _ hj => by
      rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hj; simp [hj]) using 1

end Factor

section Ray
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Along the ray `τ ↦ τ • q`, the `k`-th derivative is `D^k h(τ q)(q, …, q)`. -/
theorem ray_iteratedDeriv (h : E → ℝ) (hh : ContDiff ℝ 3 h) (q : E) (k : ℕ) (hk : k ≤ 3)
    (τ : ℝ) :
    iteratedDeriv k (fun t : ℝ => h (t • q)) τ = iteratedFDeriv ℝ k h (τ • q) (fun _ => q) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight q
  have e : (fun t : ℝ => h (t • q)) = h ∘ L := rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, e, L.iteratedFDeriv_comp_right hh τ (by exact_mod_cast hk),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L]

theorem ray_hasDeriv (h : E → ℝ) (hh : ContDiff ℝ 3 h) (q : E) (k : ℕ) (hk : k < 3) (τ : ℝ) :
    HasDerivAt (iteratedDeriv k (fun t : ℝ => h (t • q)))
      (iteratedDeriv (k + 1) (fun t : ℝ => h (t • q)) τ) τ := by
  have hφ : ContDiff ℝ 3 (fun t : ℝ => h (t • q)) := hh.comp (contDiff_id.smul contDiff_const)
  have hd := (hφ.differentiable_iteratedDeriv k (by exact_mod_cast hk)) τ
  rw [iteratedDeriv_succ]; exact hd.hasDerivAt

/-- Third-order Taylor bound along a ray (constant not optimized). -/
theorem ray_taylor (h : E → ℝ) (hh : ContDiff ℝ 3 h) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 h x‖ ≤ M) (q : E) :
    |h q - (h 0 + fderiv ℝ h 0 q + fderiv ℝ (fderiv ℝ h) 0 q q / 2)| ≤ M * ‖q‖ ^ 3 := by
  set φ : ℝ → ℝ := fun t => h (t • q)
  set d : ℕ → ℝ → ℝ := fun k => iteratedDeriv k φ
  set K := M * ‖q‖ ^ 3
  have hd : ∀ k < 3, ∀ τ, HasDerivAt (d k) (d (k + 1) τ) τ := fun k hk τ =>
    ray_hasDeriv h hh q k hk τ
  have h3 : ∀ τ, |d 3 τ| ≤ K := fun τ => by
    simp only [d, φ]
    rw [ray_iteratedDeriv h hh q 3 le_rfl τ]
    refine ((iteratedFDeriv ℝ 3 h (τ • q)).le_opNorm _).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have I01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have I11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- step 1
  have s1 : ∀ τ ∈ Icc (0 : ℝ) 1, |d 2 τ - d 2 0| ≤ K := fun τ hτ => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := d 2) (f' := d 3) (C := K)
      (fun x _ => (hd 2 (by norm_num) x).hasDerivWithinAt) (fun x _ => h3 x) τ hτ
    simp only [Real.norm_eq_abs, sub_zero] at this
    nlinarith [hτ.2, abs_nonneg (d 2 τ - d 2 0), show 0 ≤ K from (abs_nonneg _).trans (h3 0)]
  -- step 2
  set g2 : ℝ → ℝ := fun τ => d 1 τ - d 2 0 * τ
  have s2 : ∀ τ ∈ Icc (0 : ℝ) 1, |g2 τ - g2 0| ≤ K := fun τ hτ => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g2) (f' := fun x => d 2 x - d 2 0)
      (C := K) (fun x _ => by
        have := ((hd 1 (by norm_num) x).sub ((hasDerivAt_id x).const_mul (d 2 0)))
        simpa using this.hasDerivWithinAt)
      (fun x hx => by simpa [Real.norm_eq_abs] using s1 x (Ico_subset_Icc_self hx)) τ hτ
    simp only [Real.norm_eq_abs, sub_zero] at this
    nlinarith [hτ.2, abs_nonneg (g2 τ - g2 0), show 0 ≤ K from (abs_nonneg _).trans (h3 0)]
  -- step 3
  set g3 : ℝ → ℝ := fun τ => d 0 τ - d 1 0 * τ - d 2 0 * τ ^ 2 / 2
  have s3 := norm_image_sub_le_of_norm_deriv_le_segment' (f := g3)
      (f' := fun x => g2 x - g2 0) (C := K) (fun x _ => by
        have := (((hd 0 (by norm_num) x).sub ((hasDerivAt_id x).const_mul (d 1 0))).sub
          (((hasDerivAt_pow 2 x).const_mul (d 2 0)).div_const 2))
        convert this.hasDerivWithinAt using 1
        simp [g2]; ring)
      (fun x hx => by simpa [Real.norm_eq_abs] using s2 x (Ico_subset_Icc_self hx)) 1 I11
  simp only [Real.norm_eq_abs, sub_zero, mul_one] at s3
  have e0 : ∀ τ, d 0 τ = h (τ • q) := fun τ => by simp [d, φ]
  have e1 : d 1 0 = fderiv ℝ h 0 q := by
    simp only [d, φ]; rw [ray_iteratedDeriv h hh q 1 (by norm_num) 0, iteratedFDeriv_one_apply]
    simp
  have e2 : d 2 0 = fderiv ℝ (fderiv ℝ h) 0 q q := by
    simp only [d, φ]; rw [ray_iteratedDeriv h hh q 2 (by norm_num) 0, iteratedFDeriv_two_apply]
    simp
  have : g3 1 - g3 0 = h q - (h 0 + fderiv ℝ h 0 q + fderiv ℝ (fderiv ℝ h) 0 q q / 2) := by
    simp only [g3, e0, e1, e2]; simp; ring
  rw [← this]; exact s3

/-- Polynomial form on the plane, as needed by `hermite_taylor_bound2`. -/
theorem plane_taylor (h : ℝ × ℝ → ℝ) (hh : ContDiff ℝ 3 h) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 3 h x‖ ≤ M) :
    ∃ c00 c10 c01 c20 c11 c02 : ℝ, ∀ q : ℝ × ℝ,
      |h q - (c00 + c10 * q.1 + c01 * q.2 + c20 * q.1 ^ 2 + c11 * (q.1 * q.2) + c02 * q.2 ^ 2)|
        ≤ M * (|q.1| + |q.2|) ^ 3 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set D1 := fderiv ℝ h 0
  set D2 := fderiv ℝ (fderiv ℝ h) 0
  refine ⟨h 0, D1 (1, 0), D1 (0, 1), D2 (1, 0) (1, 0) / 2,
    (D2 (1, 0) (0, 1) + D2 (0, 1) (1, 0)) / 2, D2 (0, 1) (0, 1) / 2, fun q => ?_⟩
  have hq : q = q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  have T := ray_taylor h hh hM q
  have p1 : D1 q = q.1 * D1 (1, 0) + q.2 * D1 (0, 1) := by
    rw [show D1 q = D1 (q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ))) from congrArg D1 hq]
    simp only [map_add, map_smul, smul_eq_mul]
  have p2 : D2 q q = q.1 ^ 2 * D2 (1, 0) (1, 0) + q.1 * q.2 * (D2 (1, 0) (0, 1) +
      D2 (0, 1) (1, 0)) + q.2 ^ 2 * D2 (0, 1) (0, 1) := by
    rw [show D2 q q = D2 (q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ)))
      (q.1 • ((1 : ℝ), (0 : ℝ)) + q.2 • ((0 : ℝ), (1 : ℝ))) from congrArg (fun z => D2 z z) hq]
    simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      smul_eq_mul]
    ring
  rw [p1, p2] at T
  have hn : ‖q‖ ≤ |q.1| + |q.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (abs_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  calc _ = |h q - (h 0 + (q.1 * D1 (1, 0) + q.2 * D1 (0, 1)) + (q.1 ^ 2 * D2 (1, 0) (1, 0) +
        q.1 * q.2 * (D2 (1, 0) (0, 1) + D2 (0, 1) (1, 0)) + q.2 ^ 2 * D2 (0, 1) (0, 1)) / 2)| := by
          congr 1; ring
    _ ≤ M * ‖q‖ ^ 3 := T
    _ ≤ M * (|q.1| + |q.2|) ^ 3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 3) hM0

end Ray

section Lip

def gd3 (x : ℝ) : ℝ := (3 * x - x ^ 3) * gd0 x

theorem gd2_hasDeriv (x : ℝ) : HasDerivAt gd2 (gd3 x) x := by
  have h := (((hasDerivAt_pow 2 x).sub_const 1)).mul (gd0_hasDeriv x)
  have e : gd2 = fun y => (y ^ 2 - 1) * gd0 y := funext fun y => rfl
  rw [e]; convert h using 1; simp [gd3, gd1]; ring

theorem gd3_abs (x : ℝ) : |gd3 x| ≤ 3 := by
  unfold gd3
  rw [abs_mul, abs_of_nonneg (gd0_nonneg x)]
  have h1 := gd0_le x
  have h3 := gd_mul_exp x
  set t := |x|
  have ht : 0 ≤ t := abs_nonneg x
  have hx2 : x ^ 2 = t ^ 2 := (sq_abs x).symm
  have hq := Real.quadratic_le_exp_of_nonneg (by positivity : 0 ≤ x ^ 2 / 2)
  have hp : |3 * x - x ^ 3| ≤ 3 * t + t ^ 3 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_pow]; norm_num; rfl
  have hb : 3 * t + t ^ 3 ≤ 6 * (1 + x ^ 2 / 2 + (x ^ 2 / 2) ^ 2 / 2) := by
    rw [hx2]; nlinarith [sq_nonneg (t - 1), sq_nonneg (t - 2), sq_nonneg (t ^ 2 - 2 * t)]
  calc |3 * x - x ^ 3| * gd0 x ≤ (6 * rexp (x ^ 2 / 2)) * ((1 / 2) * rexp (-x ^ 2 / 2)) :=
        mul_le_mul (hp.trans (hb.trans (by linarith))) h1 (gd0_nonneg x) (by positivity)
    _ = 3 := by nlinarith

theorem cdf_iter_lip (m : ℕ) (hm : m ≤ 3) (y : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |iteratedDeriv m Φc (y + δ) - iteratedDeriv m Φc y| ≤ 3 * δ := by
  have key : ∃ D : ℝ → ℝ, (∀ x, HasDerivAt (iteratedDeriv m Φc) (D x) x) ∧ ∀ x, |D x| ≤ 3 := by
    interval_cases m
    · exact ⟨gd0, fun x => by simpa using cdf_hasDeriv x, fun x => (gd0_abs x).trans (by norm_num)⟩
    · exact ⟨gd1, fun x => by rw [iter_cdf_one]; exact gd0_hasDeriv x,
        fun x => (gd1_abs x).trans (by norm_num)⟩
    · exact ⟨gd2, fun x => by rw [iter_cdf_two]; exact gd1_hasDeriv x,
        fun x => (gd2_abs x).trans (by norm_num)⟩
    · exact ⟨gd3, fun x => by rw [iter_cdf_three]; exact gd2_hasDeriv x, gd3_abs⟩
  obtain ⟨D, hD, hDb⟩ := key
  have := norm_image_sub_le_of_norm_deriv_le_segment' (a := y) (b := y + δ)
    (f := iteratedDeriv m Φc) (f' := D) (C := 3) (fun x _ => (hD x).hasDerivWithinAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using hDb x) (y + δ) ⟨by linarith, le_rfl⟩
  simpa [Real.norm_eq_abs] using this

/-- `ψ_δ(z) = Φ(z + δ) - Φ(z)`. -/
def shiftDiff (δ : ℝ) (z : ℝ) : ℝ := Φc (z + δ) - Φc z

theorem shiftDiff_contDiff (δ : ℝ) : ContDiff ℝ 3 (shiftDiff δ) :=
  (cdf_contDiff.comp (contDiff_id.add contDiff_const)).sub cdf_contDiff

theorem shiftDiff_iter_bound {δ : ℝ} (hδ : 0 ≤ δ) (m : ℕ) (hm : m ≤ 3) (y : ℝ) :
    |iteratedDeriv m (shiftDiff δ) y| ≤ 3 * δ := by
  have e : shiftDiff δ = (fun z => Φc (z + δ)) - Φc := rfl
  have h1 : ContDiffAt ℝ m (fun z => Φc (z + δ)) y :=
    ((cdf_contDiff.comp (contDiff_id.add contDiff_const)).of_le (by exact_mod_cast hm)).contDiffAt
  have h2 : ContDiffAt ℝ m Φc y := (cdf_contDiff.of_le (by exact_mod_cast hm)).contDiffAt
  rw [e, iteratedDeriv_sub h1 h2, iteratedDeriv_comp_add_const]
  exact cdf_iter_lip m hm y hδ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem gfactor_iter_bound (g : ℝ → ℝ) (hg : ContDiff ℝ 3 g) {A : ℝ}
    (hA : ∀ m ≤ 3, ∀ x, |iteratedDeriv m g x| ≤ A) (c : ℝ) (L : E →L[ℝ] ℝ) (m : ℕ) (hm : m ≤ 3)
    (x : E) : ‖iteratedFDeriv ℝ m (fun y => g (c + L y)) x‖ ≤ A * ‖L‖ ^ m := by
  have hg' : ContDiff ℝ 3 (fun z : ℝ => g (c + z)) := hg.comp (contDiff_const.add contDiff_id)
  have e : (fun y => g (c + L y)) = (fun z => g (c + z)) ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hg' x (by exact_mod_cast hm)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv, prod_const,
    card_univ, Fintype.card_fin, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hA m hm _) (by positivity)

/-- Leibniz bound for a product with geometric derivative bounds. -/
theorem mul_iter_bound (f g : E → ℝ) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 3 g) (x : E)
    {n : ℕ} (hn : n ≤ 3) {A C a b : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hfb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f x‖ ≤ A * a ^ i)
    (hgb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g x‖ ≤ C * b ^ i) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ A * C * (a + b) ^ n := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hn)).trans ?_
  rw [add_pow, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hi' : i ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  have b1 := hfb i hi'
  have b2 := hgb (n - i) (Nat.sub_le _ _)
  calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖
      ≤ (n.choose i : ℝ) * (A * a ^ i) * (C * b ^ (n - i)) := by gcongr
    _ = A * C * (a ^ i * b ^ (n - i) * (n.choose i : ℝ)) := by ring

theorem prod_contDiff {ι : Type*} (u : Finset ι) (g : ι → ℝ → ℝ) (hg : ∀ j, ContDiff ℝ 3 (g j))
    (c : ι → ℝ) (L : ι → E →L[ℝ] ℝ) :
    ContDiff ℝ 3 (fun y => ∏ j ∈ u, g j (c j + L j y)) :=
  contDiff_prod fun j _ => (hg j).comp (contDiff_const.add (L j).contDiff)

/-- Threshold-shift difference of a product of CDF factors:
`‖D^n (∏ Φ(cⱼ + δ + Lⱼ·) - ∏ Φ(cⱼ + Lⱼ·))‖ ≤ |u| · 3δ · (Σ ‖Lⱼ‖)^n`. -/
theorem diff_prod_bound {ι : Type*} [DecidableEq ι] (c : ι → ℝ) (L : ι → E →L[ℝ] ℝ)
    {δ : ℝ} (hδ : 0 ≤ δ) (u : Finset ι) :
    ∀ n ≤ 3, ∀ x, ‖iteratedFDeriv ℝ n (fun y => ∏ j ∈ u, Φc (c j + δ + L j y) -
      ∏ j ∈ u, Φc (c j + L j y)) x‖ ≤ u.card * (3 * δ) * (∑ j ∈ u, ‖L j‖) ^ n := by
  induction u using Finset.induction_on with
  | empty =>
    intro n _ x
    have e : (fun y : E => ∏ j ∈ (∅ : Finset ι), Φc (c j + δ + L j y) -
        ∏ j ∈ (∅ : Finset ι), Φc (c j + L j y)) = fun _ => (0 : ℝ) := by
      funext y; simp
    rw [e, iteratedFDeriv_zero_fun]; simp
  | insert a u ha ih =>
    intro n hn x
    set P : E → ℝ := fun y => ∏ j ∈ u, Φc (c j + δ + L j y)
    set Q : E → ℝ := fun y => ∏ j ∈ u, Φc (c j + L j y)
    set fa : E → ℝ := fun y => Φc (c a + δ + L a y)
    set ga : E → ℝ := fun y => shiftDiff δ (c a + L a y)
    have hP : ContDiff ℝ 3 P := prod_contDiff u (fun _ => Φc) (fun _ => cdf_contDiff)
      (fun j => c j + δ) L
    have hQ : ContDiff ℝ 3 Q := prod_contDiff u (fun _ => Φc) (fun _ => cdf_contDiff) c L
    have hfa : ContDiff ℝ 3 fa := factor_contDiff _ _
    have hga : ContDiff ℝ 3 ga := (shiftDiff_contDiff δ).comp (contDiff_const.add (L a).contDiff)
    have e : (fun y => ∏ j ∈ insert a u, Φc (c j + δ + L j y) - ∏ j ∈ insert a u, Φc (c j + L j y))
        = (fun y => fa y * (P y - Q y)) + (fun y => ga y * Q y) := by
      funext y
      simp only [prod_insert ha, Pi.add_apply, fa, ga, P, Q, shiftDiff]
      ring_nf
    have hPQ : ContDiff ℝ 3 (fun y => P y - Q y) := hP.sub hQ
    rw [e, iteratedFDeriv_add_apply ((hfa.mul hPQ).of_le (by exact_mod_cast hn)).contDiffAt
      ((hga.mul hQ).of_le (by exact_mod_cast hn)).contDiffAt]
    refine (norm_add_le _ _).trans ?_
    have hS : 0 ≤ ∑ j ∈ u, ‖L j‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have t1 := mul_iter_bound fa (fun y => P y - Q y) hfa hPQ x hn zero_le_one
      (by positivity : (0 : ℝ) ≤ u.card * (3 * δ)) (norm_nonneg (L a)) hS
      (fun i hi => by simpa using factor_iter_bound (c a + δ) (L a) i (hi.trans hn) x)
      (fun i hi => ih i (hi.trans hn) x)
    have t2 := mul_iter_bound ga Q hga hQ x hn (by positivity : (0 : ℝ) ≤ 3 * δ) zero_le_one
      (norm_nonneg (L a)) hS
      (fun i hi => gfactor_iter_bound _ (shiftDiff_contDiff δ)
        (fun m hm y => shiftDiff_iter_bound hδ m hm y) (c a) (L a) i (hi.trans hn) x)
      (fun i hi => by simpa using prod_iter_bound u c L i (hi.trans hn) x)
    rw [card_insert_of_not_mem ha, sum_insert ha]
    push_cast
    nlinarith [t1, t2]

end Lip

section Row

/-- The plane functional `q ↦ α q₁ + β q₂`. -/
def planeL (α β : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  α • ContinuousLinearMap.fst ℝ ℝ ℝ + β • ContinuousLinearMap.snd ℝ ℝ ℝ

theorem planeL_apply (α β : ℝ) (q : ℝ × ℝ) : planeL α β q = α * q.1 + β * q.2 := by
  simp [planeL]

theorem planeL_norm (α β : ℝ) : ‖planeL α β‖ ≤ |α| + |β| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun q => ?_
  rw [planeL_apply, Real.norm_eq_abs]
  have h1 : |q.1| ≤ ‖q‖ := norm_fst_le q
  have h2 : |q.2| ≤ ‖q‖ := norm_snd_le q
  calc |α * q.1 + β * q.2| ≤ |α| * |q.1| + |β| * |q.2| := by
        refine (abs_add _ _).trans ?_; rw [abs_mul, abs_mul]
    _ ≤ |α| * ‖q‖ + |β| * ‖q‖ := by gcongr
    _ = (|α| + |β|) * ‖q‖ := by ring

theorem abs_prod_cdf_le {ι : Type*} (u : Finset ι) (f : ι → ℝ) :
    |∏ j ∈ u, Φc (f j)| ≤ 1 := by
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _) fun j _ => cdf_abs _

/-- **Per-row Lipschitz bound.** For a Hermite row weight of total degree 3, the threshold shift
`δ` of a product of normal CDF factors (the conditional orthant probability, all other rows
Gaussian) costs `|u| · 3δ · (Σⱼ (|αⱼ| + |βⱼ|))³ · E[|He_a He_b| (|G| + |Z|)³]`. -/
theorem row_lip {ι : Type*} [DecidableEq ι] (a b : ℕ) (hab : a + b = 3) (u : Finset ι)
    (c α β : ι → ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    |∫ q : ℝ × ℝ, he a q.1 * he b q.2 * (∏ j ∈ u, Φc (c j + δ + (α j * q.1 + β j * q.2)) -
        ∏ j ∈ u, Φc (c j + (α j * q.1 + β j * q.2)))
        ∂((gaussianReal 0 1).prod (gaussianReal 0 1))| ≤
      u.card * (3 * δ) * (∑ j ∈ u, (|α j| + |β j|)) ^ 3 *
        ∫ q : ℝ × ℝ, |he a q.1 * he b q.2| * (|q.1| + |q.2|) ^ 3
          ∂((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  set L : ι → ℝ × ℝ →L[ℝ] ℝ := fun j => planeL (α j) (β j)
  set h : ℝ × ℝ → ℝ := fun q => ∏ j ∈ u, Φc (c j + δ + L j q) - ∏ j ∈ u, Φc (c j + L j q)
  have eh : (fun q : ℝ × ℝ => he a q.1 * he b q.2 * (∏ j ∈ u, Φc (c j + δ +
      (α j * q.1 + β j * q.2)) - ∏ j ∈ u, Φc (c j + (α j * q.1 + β j * q.2)))) =
      fun q => he a q.1 * he b q.2 * h q := by
    funext q; simp only [h, L, planeL_apply]
  rw [eh]
  have hc : ContDiff ℝ 3 h :=
    (prod_contDiff u (fun _ => Φc) (fun _ => cdf_contDiff) (fun j => c j + δ) L).sub
      (prod_contDiff u (fun _ => Φc) (fun _ => cdf_contDiff) c L)
  set M := u.card * (3 * δ) * (∑ j ∈ u, (|α j| + |β j|)) ^ 3
  have hM : ∀ x, ‖iteratedFDeriv ℝ 3 h x‖ ≤ M := fun x => by
    refine (diff_prod_bound c L hδ u 3 le_rfl x).trans ?_
    have hs : ∑ j ∈ u, ‖L j‖ ≤ ∑ j ∈ u, (|α j| + |β j|) :=
      Finset.sum_le_sum fun j _ => planeL_norm _ _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (Finset.sum_nonneg fun _ _ => norm_nonneg _) hs 3) (by positivity)
  obtain ⟨c00, c10, c01, c20, c11, c02, hT⟩ := plane_taylor h hc hM
  refine hermite_taylor_bound2 a b hab h hc.continuous.measurable (K := 2) (fun q => ?_)
    c00 c10 c01 c20 c11 c02 M hT
  refine (abs_sub _ _).trans ?_
  linarith [abs_prod_cdf_le u (fun j => c j + δ + L j q), abs_prod_cdf_le u (fun j => c j + L j q)]

end Row

end Section811
end OrdinaryWildThreeHalves
