/-
  The full covariance term splits exactly over blocks (Theorem 4.2, blockwise comparison).
  With `U_J(v) = ∏_{j∈J} Φ((u_j - v_j)/√λ)` (the smoothed exceedance indicator of block `J`),
  `sOrth = Σ_J (-1)^{|J|} U_J` (`sOrth_expand`), hence the averaged Hessian splits:
  `hessE = Σ_J (-1)^{|J|} hessJ J` (`hessE_expand`), and the full first-order term
  `H = ½ Σ Δ hessE = Σ_J (-1)^{|J|} HJf J` (`fullH_expand`). Its truncation to small kept blocks
  costs only the blocks that are large or touch a deleted column (`fullH_sieve_le`).
-/
import SelfNormalized.Section814MovedBlock
import SelfNormalized.Section812CovLin

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {k : ℕ}

theorem Φc_neg (x : ℝ) : Φc (-x) = 1 - Φc x := by
  rw [← std_ge_eq]
  have hac := gaussianReal_absolutelyContinuous (0 : ℝ) (one_ne_zero)
  have h0 : (gaussianReal 0 1) {x} = 0 := hac (Real.volume_singleton)
  have hc : (gaussianReal 0 1).real (Ici x) = 1 - (gaussianReal 0 1).real (Iio x) := by
    rw [← Set.compl_Iio, measureReal_compl measurableSet_Iio, measureReal_univ_eq_one]
  rw [hc, measureReal_congr (Iio_ae_eq_Iic' h0)]
  rfl

/-- The smoothed exceedance indicator of a block. -/
def uOrth (lam : ℝ) (u : Fin k → ℝ) (J : Finset (Fin k)) (v : Fin k → ℝ) : ℝ :=
  ∏ j ∈ J, Φc ((u j - v j) / √lam)

theorem sOrth_expand (lam : ℝ) (u : Fin k → ℝ) :
    sOrth lam u = fun v => ∑ J ∈ (univ : Finset (Fin k)).powerset,
      ((-1 : ℝ) ^ J.card) • uOrth lam u J v := by
  funext v
  unfold sOrth uOrth
  have h : ∀ j, Φc ((v j - u j) / √lam) = -Φc ((u j - v j) / √lam) + 1 := fun j => by
    rw [show (v j - u j) / √lam = -((u j - v j) / √lam) by ring, Φc_neg]; ring
  rw [Finset.prod_congr rfl fun j _ => h j, Finset.prod_add]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [Finset.prod_const_one, mul_one, Finset.prod_neg, smul_eq_mul]

theorem uOrth_eq (lam : ℝ) (u : Fin k → ℝ) (J : Finset (Fin k)) :
    uOrth lam u J = fun v => ∏ j ∈ J, Φc (u j / √lam +
      ((-1 / √lam) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) j) v) := by
  funext v
  refine Finset.prod_congr rfl fun j _ => congrArg Φc ?_
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]
  ring

theorem uOrth_contDiff (lam : ℝ) (u : Fin k → ℝ) (J : Finset (Fin k)) :
    ContDiff ℝ 4 (uOrth lam u J) := by
  rw [uOrth_eq]
  exact contDiff_prod fun j _ => factor_contDiff4 _ _

theorem uOrth_d2 {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (J : Finset (Fin k)) (x : Fin k → ℝ) :
    ‖iteratedFDeriv ℝ 2 (uOrth lam u J) x‖ ≤ (3 * k / √lam) ^ 2 := by
  classical
  have hs : 0 < √lam := Real.sqrt_pos.2 hl
  rw [uOrth_eq]
  refine (prod4_iter_bound J _ _ 2 (by norm_num) x).trans ?_
  refine pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) ?_ 2
  have hL : ∀ j : Fin k, ‖(-1 / √lam) • ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin k => ℝ) j‖ ≤ 1 / √lam := fun j => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, norm_mul, Real.norm_eq_abs]
    rw [abs_div, abs_neg, abs_one, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (by positivity)
  calc ∑ j ∈ J, 3 * ‖(-1 / √lam) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin k => ℝ) j‖ ≤ ∑ _j : Fin k, 3 * (1 / √lam) :=
        (Finset.sum_le_sum fun j _ => by linarith [hL j]).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
            fun _ _ _ => by positivity)
    _ = 3 * k / √lam := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Second partial derivative of the block exceedance indicator. -/
def hessJPt (lam : ℝ) (u : Fin k → ℝ) (J : Finset (Fin k)) (j l : Fin k) (x : Fin k → ℝ) : ℝ :=
  iteratedFDeriv ℝ 2 (uOrth lam u J) x ![Pi.single l 1, Pi.single j 1]

theorem hessJPt_continuous (lam : ℝ) (u : Fin k → ℝ) (J : Finset (Fin k)) (j l : Fin k) :
    Continuous (hessJPt lam u J j l) := by
  have hc := (uOrth_contDiff lam u J).continuous_iteratedFDeriv (m := 2)
    (by exact_mod_cast (by norm_num : (2:ℕ) ≤ 4))
  exact (continuous_eval_const _).comp hc

theorem hessJPt_abs {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (J : Finset (Fin k)) (j l : Fin k)
    (x : Fin k → ℝ) : |hessJPt lam u J j l x| ≤ (3 * k / √lam) ^ 2 := by
  classical
  unfold hessJPt
  rw [← Real.norm_eq_abs]
  refine ((iteratedFDeriv ℝ 2 (uOrth lam u J) x).le_opNorm _).trans ?_
  have hp : ∏ i : Fin 2, ‖(![Pi.single l 1, Pi.single j 1] : Fin 2 → Fin k → ℝ) i‖ ≤ 1 := by
    refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun i _ => ?_
    have h1 : ∀ m : Fin k, ‖(Pi.single m 1 : Fin k → ℝ)‖ ≤ 1 := fun m => by
      refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
      by_cases h : i = m
      · subst h; simp
      · simp [Pi.single_apply, h]
    fin_cases i
    · exact h1 l
    · exact h1 j
  calc ‖iteratedFDeriv ℝ 2 (uOrth lam u J) x‖ * _ ≤ (3 * k / √lam) ^ 2 * 1 :=
        mul_le_mul (uOrth_d2 hl u J x) hp (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (by positivity)
    _ = _ := mul_one _

theorem hessPt_expand (lam : ℝ) (u : Fin k → ℝ) (j l : Fin k) (x : Fin k → ℝ) :
    hessPt lam u j l x = ∑ J ∈ (univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ J.card * hessJPt lam u J j l x := by
  unfold hessPt hessJPt
  rw [sOrth_expand, iteratedFDeriv_sum (i := 2) fun J _ =>
    ((uOrth_contDiff lam u J).of_le (by exact_mod_cast (by norm_num : (2:ℕ) ≤ 4))).const_smul _]
  rw [Finset.sum_apply, ContinuousMultilinearMap.sum_apply]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [iteratedFDeriv_const_smul_apply' ((uOrth_contDiff lam u J).contDiffAt.of_le
    (by exact_mod_cast (by norm_num : (2:ℕ) ≤ 4)))]
  rfl

/-- The averaged Hessian of a block. -/
def hessJ (lam : ℝ) (u : Fin k → ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ) (J : Finset (Fin k))
    (j l : Fin k) : ℝ :=
  ∫ y, hessJPt lam u J j l (Matrix.mulVec Bm y) ∂(stdPi (Fin k))

theorem hessJPt_integrable {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ)
    (Bm : Matrix (Fin k) (Fin k) ℝ) (J : Finset (Fin k)) (j l : Fin k) :
    Integrable (fun y => hessJPt lam u J j l (Matrix.mulVec Bm y)) (stdPi (Fin k)) :=
  Integrable.mono' (integrable_const ((3 * k / √lam) ^ 2))
    ((hessJPt_continuous lam u J j l).comp
      (Matrix.mulVecLin Bm).continuous_of_finiteDimensional |>.aestronglyMeasurable)
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hessJPt_abs hl u J j l _)

theorem hessE_expand {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ)
    (j l : Fin k) :
    hessE lam u Bm j l = ∑ J ∈ (univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ J.card * hessJ lam u Bm J j l := by
  unfold hessE hessJ
  simp_rw [hessPt_expand]
  rw [integral_finset_sum _ fun J _ => (hessJPt_integrable hl u Bm J j l).const_mul _]
  exact Finset.sum_congr rfl fun J _ => integral_const_mul _ _

theorem hessJ_abs {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (Bm : Matrix (Fin k) (Fin k) ℝ)
    (J : Finset (Fin k)) (j l : Fin k) : |hessJ lam u Bm J j l| ≤ (3 * k / √lam) ^ 2 := by
  have := norm_integral_le_of_norm_le_const (μ := stdPi (Fin k)) (C := (3 * k / √lam) ^ 2)
    (f := fun y => hessJPt lam u J j l (Matrix.mulVec Bm y))
    (ae_of_all _ fun y => by rw [Real.norm_eq_abs]; exact hessJPt_abs hl u J j l _)
  rw [measureReal_univ_eq_one, mul_one, Real.norm_eq_abs] at this
  exact this

/-- The first-order covariance term of a block. -/
def HJf (lam : ℝ) (u : Fin k → ℝ) (Bm Δ : Matrix (Fin k) (Fin k) ℝ) (J : Finset (Fin k)) : ℝ :=
  (∑ j, ∑ l, Δ j l * hessJ lam u Bm J j l) / 2

theorem fullH_expand {lam : ℝ} (hl : 0 < lam) (u : Fin k → ℝ) (Bm Δ : Matrix (Fin k) (Fin k) ℝ) :
    (∑ j, ∑ l, Δ j l * hessE lam u Bm j l) / 2 =
      ∑ J ∈ (univ : Finset (Fin k)).powerset, (-1 : ℝ) ^ J.card * HJf lam u Bm Δ J := by
  unfold HJf
  have e : ∀ j l, Δ j l * hessE lam u Bm j l / 2 = ∑ J ∈ (univ : Finset (Fin k)).powerset,
      (-1 : ℝ) ^ J.card * (Δ j l * hessJ lam u Bm J j l / 2) := fun j l => by
    rw [hessE_expand hl, Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun J _ => by ring
  calc (∑ j, ∑ l, Δ j l * hessE lam u Bm j l) / 2 =
        ∑ j, ∑ J ∈ (univ : Finset (Fin k)).powerset, ∑ l,
          (-1 : ℝ) ^ J.card * (Δ j l * hessJ lam u Bm J j l / 2) := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div]; simp_rw [e]; exact Finset.sum_comm
    _ = ∑ J ∈ (univ : Finset (Fin k)).powerset, ∑ j, ∑ l,
          (-1 : ℝ) ^ J.card * (Δ j l * hessJ lam u Bm J j l / 2) := Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_div, Finset.mul_sum]

/-- `corrSum` as a sum over all blocks. -/
theorem corrSum_powerset {p : ℕ} (S : Finset (Fin p)) (C : Finset (Fin p) → ℝ) (k' : ℕ) :
    corrSum S C k' = ∑ J ∈ (univ : Finset (Fin p)).powerset,
      if J.card ≤ k' + 1 ∧ J ⊆ S then (-1 : ℝ) ^ J.card * C J else 0 := by
  classical
  unfold corrSum
  rw [Finset.powerset_card_disjiUnion, Finset.sum_disjiUnion]
  set g : ℕ → ℝ := fun i => (-1 : ℝ) ^ i * ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
    if J ⊆ S then C J else 0
  have hrhs : ∀ i, (∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
      if J.card ≤ k' + 1 ∧ J ⊆ S then (-1 : ℝ) ^ J.card * C J else 0) =
      if i ≤ k' + 1 then g i else 0 := fun i => by
    simp only [g]
    split_ifs with hi
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun J hJ => ?_
      rw [(Finset.mem_powersetCard.mp hJ).2]
      by_cases h : J ⊆ S <;> simp [h, hi]
    · refine Finset.sum_eq_zero fun J hJ => ?_
      rw [(Finset.mem_powersetCard.mp hJ).2]; simp [hi]
  simp_rw [hrhs]
  set N := p + k' + 2
  have hz : ∀ i, p < i → g i = 0 := fun i hi => by
    simp only [g]
    rw [Finset.powersetCard_eq_empty.mpr (by simpa using hi), Finset.sum_empty, mul_zero]
  have e1 : ∑ i ∈ range (k' + 2), g i = ∑ i ∈ range N, if i ≤ k' + 1 then g i else 0 := by
    rw [← Finset.sum_filter]
    congr 1; ext i; simp only [Finset.mem_range, Finset.mem_filter, N]; omega
  have e2 : (∑ i ∈ range (univ : Finset (Fin p)).card.succ, if i ≤ k' + 1 then g i else 0) =
      ∑ i ∈ range N, if i ≤ k' + 1 then g i else 0 := by
    refine Finset.sum_subset (fun i hi => ?_) fun i hi hn => ?_
    · simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin, N] at hi ⊢; omega
    · simp only [Finset.mem_range, Finset.card_univ, Fintype.card_fin] at hn
      rw [hz i (by omega)]; simp
  rw [e1, ← e2]

/-- **Truncation of the full covariance term to small kept blocks.** -/
theorem fullH_sieve_le {p : ℕ} (S : Finset (Fin p)) (HJ : Finset (Fin p) → ℝ) (k' : ℕ) :
    |(∑ J ∈ (univ : Finset (Fin p)).powerset, (-1 : ℝ) ^ J.card * HJ J) - corrSum S HJ k'| ≤
      ∑ J ∈ (univ : Finset (Fin p)).powerset,
        if J.card ≤ k' + 1 ∧ J ⊆ S then 0 else |HJ J| := by
  rw [corrSum_powerset, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  split_ifs
  · simp
  · rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

end Section811
end OrdinaryWildThreeHalves
