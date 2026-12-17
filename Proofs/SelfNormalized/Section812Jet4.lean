/-
  §8.12, fourth-order smoothness for the covariance perturbation of smoothed orthants.
  * `cdf_contDiff4`, `cdf_iter_bound4`: `Φ` is `C⁴` with `|Φ^{(m)}| ≤ 3^m` for `m ≤ 4`;
  * `prod4_iter_bound`: `‖D^n ∏ⱼ Φ(cⱼ + Lⱼ ·)‖ ≤ (3 Σⱼ ‖Lⱼ‖)^n` for `n ≤ 4`;
  * `ray_taylor4`: fourth-order Taylor bound along rays, with the iterated derivatives at `0`.
-/
import SelfNormalized.Section812EdgeLip

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gd0_contDiff3 : ContDiff ℝ 3 gd0 := by
  unfold gd0
  exact contDiff_const.mul (Real.contDiff_exp.comp ((contDiff_id.pow 2).neg.div_const 2))

theorem cdf_contDiff4 : ContDiff ℝ 4 Φc := by
  rw [show (4 : WithTop ℕ∞) = 3 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x => (cdf_hasDeriv x).differentiableAt, by simp, ?_⟩
  rw [deriv_cdf]; exact gd0_contDiff3

theorem deriv_gd2 : deriv gd2 = gd3 := funext fun x => (gd2_hasDeriv x).deriv

theorem iter_cdf_four : iteratedDeriv 4 Φc = gd3 := by
  rw [iteratedDeriv_succ, iter_cdf_three, deriv_gd2]

theorem cdf_iter_bound4 (m : ℕ) (hm : m ≤ 4) (x : ℝ) : |iteratedDeriv m Φc x| ≤ 3 ^ m := by
  interval_cases m
  · simpa using cdf_abs x
  · rw [iter_cdf_one]; exact (gd0_abs x).trans (by norm_num)
  · rw [iter_cdf_two]; exact (gd1_abs x).trans (by norm_num)
  · rw [iter_cdf_three]; exact (gd2_abs x).trans (by norm_num)
  · rw [iter_cdf_four]; exact (gd3_abs x).trans (by norm_num)

section Factor4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem factor_contDiff4 (c : ℝ) (L : E →L[ℝ] ℝ) : ContDiff ℝ 4 (fun y => Φc (c + L y)) :=
  (cdf_contDiff4.comp (contDiff_const.add contDiff_id)).comp L.contDiff

theorem factor4_iter_bound (c : ℝ) (L : E →L[ℝ] ℝ) (m : ℕ) (hm : m ≤ 4) (x : E) :
    ‖iteratedFDeriv ℝ m (fun y => Φc (c + L y)) x‖ ≤ (3 * ‖L‖) ^ m := by
  have hg : ContDiff ℝ 4 (fun z : ℝ => Φc (c + z)) :=
    cdf_contDiff4.comp (contDiff_const.add contDiff_id)
  have e : (fun y => Φc (c + L y)) = (fun z => Φc (c + z)) ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hg x (by exact_mod_cast hm)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, norm_iteratedFDeriv_eq_norm_iteratedDeriv, prod_const,
    card_univ, Fintype.card_fin, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right (cdf_iter_bound4 m hm _) (by positivity)

theorem prod4_iter_bound {ι : Type*} [DecidableEq ι] (u : Finset ι) (c : ι → ℝ)
    (L : ι → E →L[ℝ] ℝ) (n : ℕ) (hn : n ≤ 4) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => ∏ j ∈ u, Φc (c j + L j y)) x‖ ≤
      (∑ j ∈ u, 3 * ‖L j‖) ^ n := by
  have hf : ∀ j ∈ u, ContDiff ℝ 4 (fun y => Φc (c j + L j y)) := fun j _ => factor_contDiff4 _ _
  refine (norm_iteratedFDeriv_prod_le (f := fun j y => Φc (c j + L j y)) hf (x := x) (n := n)
    (by exact_mod_cast hn)).trans ?_
  rw [Finset.sum_pow]
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [Finset.prod_multiset_map_count]
  have hsub : (p : Multiset ι).toFinset ⊆ u := fun a ha => by
    rw [Multiset.mem_toFinset] at ha
    exact Finset.mem_sym_iff.1 hp a ha
  have key : ∏ j ∈ u, ‖iteratedFDeriv ℝ (Multiset.count j (p : Multiset ι))
      (fun y => Φc (c j + L j y)) x‖ ≤
      ∏ m ∈ u, (3 * ‖L m‖) ^ Multiset.count m (p : Multiset ι) := by
    refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun j _ => ?_
    have hc : Multiset.count j (p : Multiset ι) ≤ 4 :=
      (Multiset.count_le_card _ _).trans (by simpa using hn)
    exact factor4_iter_bound _ _ _ hc x
  refine key.trans (le_of_eq ?_)
  symm
  convert Finset.prod_subset hsub (f := fun m => (3 * ‖L m‖) ^ Multiset.count m (p : Multiset ι))
    (fun j _ hj => by
      rw [Multiset.mem_toFinset, ← Multiset.count_eq_zero] at hj; simp [hj]) using 1

end Factor4

section Ray4
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ray_iteratedDeriv4 (h : E → ℝ) (hh : ContDiff ℝ 4 h) (q : E) (k : ℕ) (hk : k ≤ 4)
    (τ : ℝ) :
    iteratedDeriv k (fun t : ℝ => h (t • q)) τ = iteratedFDeriv ℝ k h (τ • q) (fun _ => q) := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight q
  have e : (fun t : ℝ => h (t • q)) = h ∘ L := rfl
  rw [iteratedDeriv_eq_iteratedFDeriv, e, L.iteratedFDeriv_comp_right hh τ (by exact_mod_cast hk),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [L]

/-- Fourth-order Taylor bound along a ray (constant not optimized). -/
theorem ray_taylor4 (h : E → ℝ) (hh : ContDiff ℝ 4 h) {M : ℝ}
    (hM : ∀ x, ‖iteratedFDeriv ℝ 4 h x‖ ≤ M) (q : E) :
    |h q - (h 0 + iteratedFDeriv ℝ 1 h 0 (fun _ => q) + iteratedFDeriv ℝ 2 h 0 (fun _ => q) / 2 +
      iteratedFDeriv ℝ 3 h 0 (fun _ => q) / 6)| ≤ M * ‖q‖ ^ 4 := by
  set φ : ℝ → ℝ := fun t => h (t • q)
  set d : ℕ → ℝ → ℝ := fun k => iteratedDeriv k φ
  set K := M * ‖q‖ ^ 4
  have hφ : ContDiff ℝ 4 φ := hh.comp (contDiff_id.smul contDiff_const)
  have hd : ∀ k < 4, ∀ τ, HasDerivAt (d k) (d (k + 1) τ) τ := fun k hk τ => by
    have hdf := (hφ.differentiable_iteratedDeriv k (by exact_mod_cast hk)) τ
    simp only [d]; rw [iteratedDeriv_succ]; exact hdf.hasDerivAt
  have h4 : ∀ τ, |d 4 τ| ≤ K := fun τ => by
    simp only [d, φ]
    rw [ray_iteratedDeriv4 h hh q 4 le_rfl τ]
    refine ((iteratedFDeriv ℝ 4 h (τ • q)).le_opNorm _).trans ?_
    simp only [prod_const, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hM _) (by positivity)
  have hK : 0 ≤ K := (abs_nonneg _).trans (h4 0)
  have I11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  -- step 1
  have s1 : ∀ τ ∈ Icc (0 : ℝ) 1, |d 3 τ - d 3 0| ≤ K := fun τ hτ => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := d 3) (f' := d 4) (C := K)
      (fun x _ => (hd 3 (by norm_num) x).hasDerivWithinAt) (fun x _ => h4 x) τ hτ
    simp only [Real.norm_eq_abs, sub_zero] at this
    nlinarith [hτ.2, abs_nonneg (d 3 τ - d 3 0)]
  -- step 2
  set g2 : ℝ → ℝ := fun τ => d 2 τ - d 3 0 * τ
  have s2 : ∀ τ ∈ Icc (0 : ℝ) 1, |g2 τ - g2 0| ≤ K := fun τ hτ => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g2) (f' := fun x => d 3 x - d 3 0)
      (C := K) (fun x _ => by
        have := ((hd 2 (by norm_num) x).sub ((hasDerivAt_id x).const_mul (d 3 0)))
        simpa using this.hasDerivWithinAt)
      (fun x hx => by simpa [Real.norm_eq_abs] using s1 x (Ico_subset_Icc_self hx)) τ hτ
    simp only [Real.norm_eq_abs, sub_zero] at this
    nlinarith [hτ.2, abs_nonneg (g2 τ - g2 0)]
  -- step 3
  set g3 : ℝ → ℝ := fun τ => d 1 τ - d 2 0 * τ - d 3 0 * τ ^ 2 / 2
  have s3 : ∀ τ ∈ Icc (0 : ℝ) 1, |g3 τ - g3 0| ≤ K := fun τ hτ => by
    have := norm_image_sub_le_of_norm_deriv_le_segment' (f := g3)
      (f' := fun x => g2 x - g2 0) (C := K) (fun x _ => by
        have := (((hd 1 (by norm_num) x).sub ((hasDerivAt_id x).const_mul (d 2 0))).sub
          (((hasDerivAt_pow 2 x).const_mul (d 3 0)).div_const 2))
        convert this.hasDerivWithinAt using 1
        simp [g2]; ring)
      (fun x hx => by simpa [Real.norm_eq_abs] using s2 x (Ico_subset_Icc_self hx)) τ hτ
    simp only [Real.norm_eq_abs, sub_zero] at this
    nlinarith [hτ.2, abs_nonneg (g3 τ - g3 0)]
  -- step 4
  set g4 : ℝ → ℝ := fun τ => d 0 τ - d 1 0 * τ - d 2 0 * τ ^ 2 / 2 - d 3 0 * τ ^ 3 / 6
  have s4 := norm_image_sub_le_of_norm_deriv_le_segment' (f := g4)
      (f' := fun x => g3 x - g3 0) (C := K) (fun x _ => by
        have := ((((hd 0 (by norm_num) x).sub ((hasDerivAt_id x).const_mul (d 1 0))).sub
          (((hasDerivAt_pow 2 x).const_mul (d 2 0)).div_const 2)).sub
          (((hasDerivAt_pow 3 x).const_mul (d 3 0)).div_const 6))
        convert this.hasDerivWithinAt using 1
        simp [g3]; ring)
      (fun x hx => by simpa [Real.norm_eq_abs] using s3 x (Ico_subset_Icc_self hx)) 1 I11
  simp only [Real.norm_eq_abs, sub_zero, mul_one] at s4
  have e0 : ∀ τ, d 0 τ = h (τ • q) := fun τ => by simp [d, φ]
  have ek : ∀ k ≤ 4, d k 0 = iteratedFDeriv ℝ k h 0 (fun _ => q) := fun k hk => by
    simp only [d, φ]; rw [ray_iteratedDeriv4 h hh q k hk 0, zero_smul]
  have : g4 1 - g4 0 = h q - (h 0 + iteratedFDeriv ℝ 1 h 0 (fun _ => q) +
      iteratedFDeriv ℝ 2 h 0 (fun _ => q) / 2 + iteratedFDeriv ℝ 3 h 0 (fun _ => q) / 6) := by
    simp only [g4, e0, ek 1 (by norm_num), ek 2 (by norm_num), ek 3 (by norm_num)]
    simp; ring
  rw [← this]; exact s4

end Ray4

end Section811
end OrdinaryWildThreeHalves
