/-
  §8.12, Gaussian interpolation, step 1: the Stein contraction
  `E[Df(c + √θ Dξ)(Dξ)] = √θ Σₐ E[D²f(c + √θ Dξ)(Deₐ, Deₐ)]` for `f` with bounded first and second
  derivatives (`stein_lin`).
-/
import SelfNormalized.Section812Stein

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {k : ℕ}

theorem mulVec_eq_sum (D : Matrix (Fin k) (Fin k) ℝ) (ξ : Fin k → ℝ) :
    Matrix.mulVec D ξ = ∑ a, ξ a • Matrix.mulVec D (Pi.single a 1) := by
  ext j
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [Pi.single_apply, hb]) (by simp)]
  simp [mul_comm]

theorem update_eq_add (ξ : Fin k → ℝ) (a : Fin k) (t : ℝ) :
    Function.update ξ a t = ξ + (t - ξ a) • (Pi.single a 1 : Fin k → ℝ) := by
  ext j
  by_cases h : j = a
  · subst h; simp
  · simp [Function.update_of_ne h, Pi.single_apply, h]

/-- **Stein contraction for one direction.** For `f` with bounded `Df`, `D²f`:
`E[ξₐ Df(c + √θ Dξ)(Deₐ)] = √θ E[D²f(c + √θ Dξ)(Deₐ, Deₐ)]`. -/
theorem stein_dir {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {M : ℝ}
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (c : Fin (m + 1) → ℝ) (θ : ℝ) (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (a : Fin (m + 1)) :
    ∫ ξ, ξ a * fderiv ℝ f (c + √θ • Matrix.mulVec D ξ) (Matrix.mulVec D (Pi.single a 1))
        ∂(stdPi (Fin (m + 1))) =
      √θ * ∫ ξ, fderiv ℝ (fderiv ℝ f) (c + √θ • Matrix.mulVec D ξ)
        (Matrix.mulVec D (Pi.single a 1)) (Matrix.mulVec D (Pi.single a 1))
        ∂(stdPi (Fin (m + 1))) := by
  set e := Matrix.mulVec D (Pi.single a 1)
  set X : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun ξ => c + √θ • Matrix.mulVec D ξ
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hdf : Differentiable ℝ (fderiv ℝ f) := hf1.differentiable (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  have hX : Continuous X := continuous_const.add
    ((Matrix.mulVecLin D).continuous_of_finiteDimensional.const_smul _)
  have hM : 0 ≤ M := (norm_nonneg _).trans (h1 0)
  have hXu : ∀ ξ t, X (Function.update ξ a t) = X ξ + (t - ξ a) • (√θ • e) := fun ξ t => by
    simp only [X, update_eq_add, Matrix.mulVec_add, Matrix.mulVec_smul, smul_add, e]
    rw [smul_comm]; abel
  set C := M * ‖e‖ + |√θ| * M * ‖e‖ ^ 2
  have hG : ∀ ξ, HasDerivAt (fun t => fderiv ℝ f (X (Function.update ξ a t)) e)
      (√θ * fderiv ℝ (fderiv ℝ f) (X ξ) e e) (ξ a) := fun ξ => by
    have hline : HasDerivAt (fun t : ℝ => X ξ + (t - ξ a) • (√θ • e)) (√θ • e) (ξ a) := by
      have := ((hasDerivAt_id (ξ a)).sub_const (ξ a)).smul_const (√θ • e)
      simpa using this.const_add (X ξ)
    have hcomp := (hdf (X ξ + (ξ a - ξ a) • (√θ • e))).hasFDerivAt.comp_hasDerivAt (ξ a) hline
    simp only [sub_self, zero_smul, add_zero] at hcomp
    have hev := (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp_hasDerivAt (ξ a) hcomp
    simp only [hXu]
    convert hev using 1
    simp [map_smul, smul_eq_mul]
  have key := stein_coord a (G := fun ξ => fderiv ℝ f (X ξ) e)
    (G' := fun ξ => √θ * fderiv ℝ (fderiv ℝ f) (X ξ) e e) hG (C := C)
    (fun ξ => by
      rw [← Real.norm_eq_abs]
      calc ‖fderiv ℝ f (X ξ) e‖ ≤ ‖fderiv ℝ f (X ξ)‖ * ‖e‖ := (fderiv ℝ f (X ξ)).le_opNorm e
        _ ≤ M * ‖e‖ := mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _)
        _ ≤ C := le_add_of_nonneg_right (by positivity))
    (fun ξ => by
      rw [abs_mul]
      have : |fderiv ℝ (fderiv ℝ f) (X ξ) e e| ≤ M * ‖e‖ ^ 2 := by
        rw [← Real.norm_eq_abs]
        calc ‖fderiv ℝ (fderiv ℝ f) (X ξ) e e‖ ≤ ‖fderiv ℝ (fderiv ℝ f) (X ξ) e‖ * ‖e‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ (fderiv ℝ f) (X ξ)‖ * ‖e‖) * ‖e‖ :=
              mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
          _ ≤ (M * ‖e‖) * ‖e‖ := by gcongr; exact h2 _
          _ = M * ‖e‖ ^ 2 := by ring
      calc |√θ| * |fderiv ℝ (fderiv ℝ f) (X ξ) e e| ≤ |√θ| * (M * ‖e‖ ^ 2) :=
            mul_le_mul_of_nonneg_left this (abs_nonneg _)
        _ = |√θ| * M * ‖e‖ ^ 2 := by ring
        _ ≤ C := le_add_of_nonneg_left (by positivity))
    ((hc1.comp hX).clm_apply continuous_const)
    ((continuous_const.mul (((hc2.comp hX).clm_apply continuous_const).clm_apply
      continuous_const)).measurable)
  exact key.trans (integral_const_mul _ _)

/-- **Stein contraction.** `E[Df(c + √θDξ)(Dξ)] = √θ Σₐ E[D²f(c + √θDξ)(Deₐ, Deₐ)]`. -/
theorem stein_lin {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {M : ℝ}
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (c : Fin (m + 1) → ℝ) (θ : ℝ) (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ∫ ξ, fderiv ℝ f (c + √θ • Matrix.mulVec D ξ) (Matrix.mulVec D ξ) ∂(stdPi (Fin (m + 1))) =
      √θ * ∑ a, ∫ ξ, fderiv ℝ (fderiv ℝ f) (c + √θ • Matrix.mulVec D ξ)
        (Matrix.mulVec D (Pi.single a 1)) (Matrix.mulVec D (Pi.single a 1))
        ∂(stdPi (Fin (m + 1))) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hX : Continuous fun ξ : Fin (m + 1) → ℝ => c + √θ • Matrix.mulVec D ξ :=
    continuous_const.add ((Matrix.mulVecLin D).continuous_of_finiteDimensional.const_smul _)
  have e : ∀ ξ, fderiv ℝ f (c + √θ • Matrix.mulVec D ξ) (Matrix.mulVec D ξ) =
      ∑ a, ξ a * fderiv ℝ f (c + √θ • Matrix.mulVec D ξ) (Matrix.mulVec D (Pi.single a 1)) :=
    fun ξ => by
      have hs := mulVec_eq_sum D ξ
      calc _ = fderiv ℝ f (c + √θ • Matrix.mulVec D ξ)
            (∑ a, ξ a • Matrix.mulVec D (Pi.single a 1)) := congrArg _ hs
        _ = _ := by
          rw [map_sum]; exact Finset.sum_congr rfl fun a _ => by rw [map_smul, smul_eq_mul]
  simp_rw [e]
  rw [integral_finset_sum _ fun a _ => ?_, Finset.mul_sum]
  · exact Finset.sum_congr rfl fun a _ => stein_dir f hf h1 h2 c θ D a
  · have hM : 0 ≤ M := (norm_nonneg _).trans (h1 0)
    refine Integrable.mono' ((coord_pow_integrable a 1).norm.const_mul
      (M * ‖Matrix.mulVec D (Pi.single a 1)‖)) ?_ (ae_of_all _ fun ξ => ?_)
    · exact ((continuous_apply a).mul ((hc1.comp hX).clm_apply continuous_const)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, pow_one]
      calc |ξ a| * |fderiv ℝ f (c + √θ • Matrix.mulVec D ξ) (Matrix.mulVec D (Pi.single a 1))|
          ≤ |ξ a| * (M * ‖Matrix.mulVec D (Pi.single a 1)‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [← Real.norm_eq_abs]
            exact ((fderiv ℝ f _).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (h1 _) (norm_nonneg _))
        _ = _ := by rw [Real.norm_eq_abs]; ring

/-- The interpolation path `c + √θ u + √(1-θ) v`. -/
def ipath {k : ℕ} (c u v : Fin k → ℝ) (θ : ℝ) : Fin k → ℝ := c + √θ • u + √(1 - θ) • v

theorem ipath_hasDeriv {k : ℕ} (c u v : Fin k → ℝ) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    HasDerivAt (ipath c u v) ((1 / (2 * √θ)) • u - (1 / (2 * √(1 - θ))) • v) θ := by
  have hs := (Real.hasDerivAt_sqrt h0.ne').smul_const u
  have hs1 : HasDerivAt (fun θ : ℝ => √(1 - θ)) (1 / (2 * √(1 - θ)) * (-1)) θ := by
    have := (Real.hasDerivAt_sqrt (sub_pos.2 h1).ne').comp θ ((hasDerivAt_id θ).const_sub 1)
    simpa using this
  have := (hs.const_add c).add (hs1.smul_const v)
  unfold ipath
  convert this using 1
  · ext j; simp [mul_neg, mul_one, neg_smul, sub_eq_add_neg]

section Interp
variable {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (c : Fin (m + 1) → ℝ)
  (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)

/-- The Gaussian interpolation `Ψ(θ) = E f(c + √θ D₁ξ + √(1-θ) D₀ζ)`. -/
def interp (θ : ℝ) : ℝ :=
  ∫ q, f (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
    ∂((stdPi (Fin (m + 1))).prod (stdPi (Fin (m + 1))))

/-- The interpolation derivative density `½ Σₐ [D²f(X)(D₁eₐ, D₁eₐ) - D²f(X)(D₀eₐ, D₀eₐ)]`. -/
def interpD (θ : ℝ) (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) : ℝ :=
  (∑ a, (fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
      (Matrix.mulVec D₁ (Pi.single a 1)) (Matrix.mulVec D₁ (Pi.single a 1)) -
    fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
      (Matrix.mulVec D₀ (Pi.single a 1)) (Matrix.mulVec D₀ (Pi.single a 1)))) / 2

theorem mulVec_norm_le (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (ξ : Fin (m + 1) → ℝ) :
    ‖Matrix.mulVec D ξ‖ ≤ ‖matCLM D‖ * ‖ξ‖ := by
  rw [← matCLM_apply]; exact (matCLM D).le_opNorm ξ

end Interp

section InterpStein
variable {m : ℕ}

abbrev P2k (m : ℕ) := (stdPi (Fin (m + 1))).prod (stdPi (Fin (m + 1)))

theorem int_bound_fst {g : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} (hg : Continuous g)
    {K : ℝ} (hb : ∀ q, |g q| ≤ K * ‖q.1‖) : Integrable g (P2k m) := by
  have h1 : Integrable (fun ξ : Fin (m + 1) → ℝ => K * ‖ξ‖) (stdPi (Fin (m + 1))) := by
    simpa using (normpow_integrable (ι := Fin (m + 1)) 1 (by norm_num)).const_mul K
  have h2 : Integrable (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => K * ‖q.1‖) (P2k m) := by
    have := h1.mul_prod (integrable_const (1 : ℝ) (μ := stdPi (Fin (m + 1))))
    simpa using this
  exact Integrable.mono' h2 hg.aestronglyMeasurable
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hb q)

theorem int_bound_snd {g : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} (hg : Continuous g)
    {K : ℝ} (hb : ∀ q, |g q| ≤ K * ‖q.2‖) : Integrable g (P2k m) := by
  have h1 : Integrable (fun ξ : Fin (m + 1) → ℝ => K * ‖ξ‖) (stdPi (Fin (m + 1))) := by
    simpa using (normpow_integrable (ι := Fin (m + 1)) 1 (by norm_num)).const_mul K
  have h2 : Integrable (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) => K * ‖q.2‖) (P2k m) := by
    have := (integrable_const (1 : ℝ) (μ := stdPi (Fin (m + 1)))).mul_prod h1
    simpa using this
  exact Integrable.mono' h2 hg.aestronglyMeasurable
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hb q)

theorem int_bound_const {g : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} (hg : Continuous g)
    {K : ℝ} (hb : ∀ q, |g q| ≤ K) : Integrable g (P2k m) :=
  Integrable.mono' (integrable_const K) hg.aestronglyMeasurable
    (ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hb q)

end InterpStein

section InterpU
variable {m : ℕ} (f : (Fin (m + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {M : ℝ}
  (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
  (c : Fin (m + 1) → ℝ) (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
include hf h1 h2

theorem ipath_cont (θ : ℝ) : Continuous fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
    ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ := by
  unfold ipath
  have hA := (Matrix.mulVecLin D₁).continuous_of_finiteDimensional
  have hB := (Matrix.mulVecLin D₀).continuous_of_finiteDimensional
  exact (continuous_const.add ((hA.comp continuous_fst).const_smul _)).add
    ((hB.comp continuous_snd).const_smul _)

theorem d2_int (θ : ℝ) (u : Fin (m + 1) → ℝ) :
    Integrable (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ) u u)
      (P2k m) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  refine int_bound_const (((hc2.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply
    continuous_const).clm_apply continuous_const) (K := M * ‖u‖ ^ 2) fun q => ?_
  rw [← Real.norm_eq_abs]
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ) u‖ *
        ‖u‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)‖ *
        ‖u‖) * ‖u‖ := mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ ≤ (M * ‖u‖) * ‖u‖ := by gcongr; exact h2 _
    _ = _ := by ring

/-- Stein in the `ξ` block. -/
theorem interp_stein_u (θ : ℝ) :
    ∫ q, fderiv ℝ f (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
        (Matrix.mulVec D₁ q.1) ∂(P2k m) =
      √θ * ∑ a, ∫ q, fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1)
        (Matrix.mulVec D₀ q.2) θ) (Matrix.mulVec D₁ (Pi.single a 1))
        (Matrix.mulVec D₁ (Pi.single a 1)) ∂(P2k m) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hM : 0 ≤ M := (norm_nonneg _).trans (h1 0)
  have hint : Integrable (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      fderiv ℝ f (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
        (Matrix.mulVec D₁ q.1)) (P2k m) := by
    refine int_bound_fst ((hc1.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply
      (((Matrix.mulVecLin D₁).continuous_of_finiteDimensional).comp continuous_fst))
      (K := M * ‖matCLM D₁‖) fun q => ?_
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    calc _ ≤ M * (‖matCLM D₁‖ * ‖q.1‖) :=
          mul_le_mul (h1 _) (mulVec_norm_le D₁ q.1) (norm_nonneg _) hM
      _ = _ := by ring
  have hpath : ∀ (ξ ζ : Fin (m + 1) → ℝ), ipath c (Matrix.mulVec D₁ ξ) (Matrix.mulVec D₀ ζ) θ =
      (c + √(1 - θ) • Matrix.mulVec D₀ ζ) + √θ • Matrix.mulVec D₁ ξ := fun ξ ζ => by
    unfold ipath; abel
  rw [integral_prod_symm _ hint]
  simp_rw [hpath]
  simp_rw [stein_lin f hf h1 h2 _ θ D₁]
  rw [integral_const_mul, integral_finset_sum _ fun a _ => ?_]
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hi := d2_int f hf h1 h2 c D₁ D₀ θ (Matrix.mulVec D₁ (Pi.single a 1))
    simp only [hpath] at hi
    rw [integral_prod_symm _ hi]
  · have := (d2_int f hf h1 h2 c D₁ D₀ θ (Matrix.mulVec D₁ (Pi.single a 1))).integral_prod_right
    simpa [hpath] using this

/-- Stein in the `ζ` block. -/
theorem interp_stein_v (θ : ℝ) :
    ∫ q, fderiv ℝ f (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
        (Matrix.mulVec D₀ q.2) ∂(P2k m) =
      √(1 - θ) * ∑ a, ∫ q, fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1)
        (Matrix.mulVec D₀ q.2) θ) (Matrix.mulVec D₀ (Pi.single a 1))
        (Matrix.mulVec D₀ (Pi.single a 1)) ∂(P2k m) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hM : 0 ≤ M := (norm_nonneg _).trans (h1 0)
  have hint : Integrable (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      fderiv ℝ f (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
        (Matrix.mulVec D₀ q.2)) (P2k m) := by
    refine int_bound_snd ((hc1.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply
      (((Matrix.mulVecLin D₀).continuous_of_finiteDimensional).comp continuous_snd))
      (K := M * ‖matCLM D₀‖) fun q => ?_
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ f _).le_opNorm _).trans ?_
    calc _ ≤ M * (‖matCLM D₀‖ * ‖q.2‖) :=
          mul_le_mul (h1 _) (mulVec_norm_le D₀ q.2) (norm_nonneg _) hM
      _ = _ := by ring
  have hpath : ∀ (ξ ζ : Fin (m + 1) → ℝ), ipath c (Matrix.mulVec D₁ ξ) (Matrix.mulVec D₀ ζ) θ =
      (c + √θ • Matrix.mulVec D₁ ξ) + √(1 - θ) • Matrix.mulVec D₀ ζ := fun ξ ζ => rfl
  rw [integral_prod _ hint]
  simp only [hpath]
  simp_rw [stein_lin f hf h1 h2 _ (1 - θ) D₀]
  rw [integral_const_mul, integral_finset_sum _ fun a _ => ?_]
  · congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    have hi := d2_int f hf h1 h2 c D₁ D₀ θ (Matrix.mulVec D₀ (Pi.single a 1))
    simp only [hpath] at hi
    rw [integral_prod _ hi]
  · have := (d2_int f hf h1 h2 c D₁ D₀ θ (Matrix.mulVec D₀ (Pi.single a 1))).integral_prod_left
    simpa [hpath] using this

/-- **Derivative of the Gaussian interpolation** on `(0, 1)`. -/
theorem interp_hasDeriv (h0 : ∀ x, |f x| ≤ M) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt (interp f c D₁ D₀) (∫ q, interpD f c D₁ D₀ θ q ∂(P2k m)) θ := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc1 : Continuous (fderiv ℝ f) := hf1.continuous
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hM : 0 ≤ M := (norm_nonneg _).trans (h1 0)
  set ε := min θ (1 - θ) / 2 with hε
  have hεpos : 0 < ε := div_pos (lt_min hθ0 (by linarith)) two_pos
  set K1 := 1 / (2 * √(θ / 2))
  set K2 := 1 / (2 * √((1 - θ) / 2))
  set U : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun q =>
    Matrix.mulVec D₁ q.1
  set V : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) := fun q =>
    Matrix.mulVec D₀ q.2
  set F' : ℝ → (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) → ℝ := fun θ' q =>
    fderiv ℝ f (ipath c (U q) (V q) θ') ((1 / (2 * √θ')) • U q - (1 / (2 * √(1 - θ'))) • V q)
  have hball : ∀ θ' ∈ Metric.ball θ ε, θ / 2 ≤ θ' ∧ (1 - θ) / 2 ≤ 1 - θ' := fun θ' hθ' => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hθ'
    have := min_le_left θ (1 - θ); have := min_le_right θ (1 - θ)
    constructor <;> linarith
  have hK : ∀ θ' ∈ Metric.ball θ ε, 1 / (2 * √θ') ≤ K1 ∧ 1 / (2 * √(1 - θ')) ≤ K2 :=
    fun θ' hθ' => by
      obtain ⟨a, b⟩ := hball θ' hθ'
      constructor
      · exact one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.2 (by linarith)))
          (by gcongr)
      · exact one_div_le_one_div_of_le (mul_pos two_pos (Real.sqrt_pos.2 (by linarith)))
          (by gcongr)
  have hUc : Continuous U := ((Matrix.mulVecLin D₁).continuous_of_finiteDimensional).comp
    continuous_fst
  have hVc : Continuous V := ((Matrix.mulVecLin D₀).continuous_of_finiteDimensional).comp
    continuous_snd
  have hbint : Integrable (fun q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ) =>
      M * (K1 * (‖matCLM D₁‖ * ‖q.1‖)) + M * (K2 * (‖matCLM D₀‖ * ‖q.2‖))) (P2k m) := by
    refine Integrable.add (int_bound_fst (by fun_prop) (K := M * K1 * ‖matCLM D₁‖) fun q => ?_)
      (int_bound_snd (by fun_prop) (K := M * K2 * ‖matCLM D₀‖) fun q => ?_)
    · have : 0 ≤ K1 := by positivity
      rw [abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
    · have : 0 ≤ K2 := by positivity
      rw [abs_of_nonneg (by positivity)]; ring_nf; exact le_rfl
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := P2k m)
    (F := fun θ' q => f (ipath c (U q) (V q) θ')) (F' := F') (x₀ := θ)
    (bound := fun q => M * (K1 * (‖matCLM D₁‖ * ‖q.1‖)) + M * (K2 * (‖matCLM D₀‖ * ‖q.2‖)))
    hεpos
    (Filter.Eventually.of_forall fun θ' =>
      (hdf.continuous.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ')).aestronglyMeasurable)
    (int_bound_const (hdf.continuous.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)) fun q => h0 _)
    ((hc1.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply
      ((hUc.const_smul _).sub (hVc.const_smul _))).aestronglyMeasurable
    (ae_of_all _ fun q θ' hθ' => by
      obtain ⟨k1, k2⟩ := hK θ' hθ'
      refine ((fderiv ℝ f _).le_opNorm _).trans ?_
      refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * √θ')),
        abs_of_nonneg (by positivity : (0:ℝ) ≤ 1 / (2 * √(1 - θ')))]
      have hu := mulVec_norm_le D₁ q.1
      have hv := mulVec_norm_le D₀ q.2
      calc ‖fderiv ℝ f (ipath c (U q) (V q) θ')‖ * (1 / (2 * √θ') * ‖U q‖ +
            1 / (2 * √(1 - θ')) * ‖V q‖)
          ≤ M * (K1 * (‖matCLM D₁‖ * ‖q.1‖) + K2 * (‖matCLM D₀‖ * ‖q.2‖)) := by
            gcongr
            all_goals first | exact h1 _ | exact hu | exact hv
        _ = _ := by ring)
    hbint
    (ae_of_all _ fun q θ' hθ' => by
      obtain ⟨a, b⟩ := hball θ' hθ'
      have hp := ipath_hasDeriv c (U q) (V q) (by linarith : 0 < θ') (by linarith : θ' < 1)
      exact (hdf _).hasFDerivAt.comp_hasDerivAt θ' hp)
  refine this.2.congr_deriv ?_
  -- evaluate the derivative
  have hsplit : ∀ q, F' θ q = (1 / (2 * √θ)) * fderiv ℝ f (ipath c (U q) (V q) θ) (U q) -
      (1 / (2 * √(1 - θ))) * fderiv ℝ f (ipath c (U q) (V q) θ) (V q) := fun q => by
    simp only [F', map_sub, map_smul, smul_eq_mul]
  have hiu : Integrable (fun q => fderiv ℝ f (ipath c (U q) (V q) θ) (U q)) (P2k m) :=
    int_bound_fst ((hc1.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply hUc)
      (K := M * ‖matCLM D₁‖) fun q => by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ f _).le_opNorm _).trans ?_
        calc _ ≤ M * (‖matCLM D₁‖ * ‖q.1‖) :=
              mul_le_mul (h1 _) (mulVec_norm_le D₁ q.1) (norm_nonneg _) hM
          _ = _ := by ring
  have hiv : Integrable (fun q => fderiv ℝ f (ipath c (U q) (V q) θ) (V q)) (P2k m) :=
    int_bound_snd ((hc1.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply hVc)
      (K := M * ‖matCLM D₀‖) fun q => by
        rw [← Real.norm_eq_abs]
        refine ((fderiv ℝ f _).le_opNorm _).trans ?_
        calc _ ≤ M * (‖matCLM D₀‖ * ‖q.2‖) :=
              mul_le_mul (h1 _) (mulVec_norm_le D₀ q.2) (norm_nonneg _) hM
          _ = _ := by ring
  simp_rw [hsplit]
  rw [integral_sub (hiu.const_mul _) (hiv.const_mul _), integral_const_mul, integral_const_mul]
  have su := interp_stein_u f hf h1 h2 c D₁ D₀ θ
  have sv := interp_stein_v f hf h1 h2 c D₁ D₀ θ
  simp only [U, V] at su sv ⊢
  rw [su, sv]
  have hsum : ∫ q, interpD f c D₁ D₀ θ q ∂(P2k m) =
      ((∑ a, ∫ q, fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
          (Matrix.mulVec D₁ (Pi.single a 1)) (Matrix.mulVec D₁ (Pi.single a 1)) ∂(P2k m)) -
        (∑ a, ∫ q, fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
          (Matrix.mulVec D₀ (Pi.single a 1)) (Matrix.mulVec D₀ (Pi.single a 1)) ∂(P2k m))) / 2 := by
    unfold interpD
    rw [integral_div]
    congr 1
    have := integral_finset_sum (μ := P2k m) Finset.univ
      (f := fun a q => fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1)
          (Matrix.mulVec D₀ q.2) θ) (Matrix.mulVec D₁ (Pi.single a 1))
          (Matrix.mulVec D₁ (Pi.single a 1)) -
        fderiv ℝ (fderiv ℝ f) (ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ)
          (Matrix.mulVec D₀ (Pi.single a 1)) (Matrix.mulVec D₀ (Pi.single a 1)))
      (fun a _ => (d2_int f hf h1 h2 c D₁ D₀ θ _).sub (d2_int f hf h1 h2 c D₁ D₀ θ _))
    rw [this, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ =>
      integral_sub (d2_int f hf h1 h2 c D₁ D₀ θ _) (d2_int f hf h1 h2 c D₁ D₀ θ _)
  rw [hsum]
  have hs : 0 < √θ := Real.sqrt_pos.2 hθ0
  have hs1 : 0 < √(1 - θ) := Real.sqrt_pos.2 (by linarith)
  field_simp
  ring

theorem ipath_cont_theta (q : (Fin (m + 1) → ℝ) × (Fin (m + 1) → ℝ)) :
    Continuous fun θ => ipath c (Matrix.mulVec D₁ q.1) (Matrix.mulVec D₀ q.2) θ := by
  unfold ipath
  exact (continuous_const.add (Real.continuous_sqrt.smul continuous_const)).add
    ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).smul continuous_const)

theorem interp_continuous (h0 : ∀ x, |f x| ≤ M) : Continuous (interp f c D₁ D₀) := by
  have hdf : Differentiable ℝ f := hf.differentiable (by norm_num)
  refine continuous_of_dominated (bound := fun _ => M)
    (fun θ => (hdf.continuous.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact h0 _)
    (integrable_const M)
    (ae_of_all _ fun q => hdf.continuous.comp (ipath_cont_theta f hf h1 h2 c D₁ D₀ q))

theorem interpD_continuous : Continuous fun θ => ∫ q, interpD f c D₁ D₀ θ q ∂(P2k m) := by
  have hf1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (m := 1) (by norm_num)
  have hc2 : Continuous (fderiv ℝ (fderiv ℝ f)) := hf1.continuous_fderiv (by norm_num)
  set K := (∑ a : Fin (m + 1), (M * ‖Matrix.mulVec D₁ (Pi.single a 1)‖ ^ 2 +
    M * ‖Matrix.mulVec D₀ (Pi.single a 1)‖ ^ 2)) / 2
  have hb : ∀ θ q, |interpD f c D₁ D₀ θ q| ≤ K := fun θ q => by
    unfold interpD
    rw [abs_div, abs_two]
    refine div_le_div_of_nonneg_right ?_ two_pos.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    refine (abs_sub _ _).trans (add_le_add ?_ ?_) <;>
    · rw [← Real.norm_eq_abs]
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _)
        (norm_nonneg _)).trans ?_
      rw [mul_assoc, ← sq]
      exact mul_le_mul_of_nonneg_right (h2 _) (sq_nonneg _)
  have hcq : ∀ θ, Continuous (interpD f c D₁ D₀ θ) := fun θ => by
    unfold interpD
    refine Continuous.div_const (continuous_finset_sum _ fun a _ => ?_) _
    exact (((hc2.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply continuous_const).clm_apply
      continuous_const).sub
      (((hc2.comp (ipath_cont f hf h1 h2 c D₁ D₀ θ)).clm_apply continuous_const).clm_apply
      continuous_const)
  refine continuous_of_dominated (bound := fun _ => K)
    (fun θ => (hcq θ).aestronglyMeasurable)
    (fun θ => ae_of_all _ fun q => by rw [Real.norm_eq_abs]; exact hb θ q)
    (integrable_const K) (ae_of_all _ fun q => ?_)
  unfold interpD
  refine Continuous.div_const (continuous_finset_sum _ fun a _ => ?_) _
  exact (((hc2.comp (ipath_cont_theta f hf h1 h2 c D₁ D₀ q)).clm_apply continuous_const).clm_apply
      continuous_const).sub
      (((hc2.comp (ipath_cont_theta f hf h1 h2 c D₁ D₀ q)).clm_apply continuous_const).clm_apply
      continuous_const)

/-- **Fundamental theorem for the interpolation.** -/
theorem interp_ftc (h0 : ∀ x, |f x| ≤ M) :
    interp f c D₁ D₀ 1 - interp f c D₁ D₀ 0 =
      ∫ θ in (0 : ℝ)..1, ∫ q, interpD f c D₁ D₀ θ q ∂(P2k m) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (interp_continuous f hf h1 h2 c D₁ D₀ h0).continuousOn
    (fun θ hθ => interp_hasDeriv f hf h1 h2 c D₁ D₀ h0 hθ.1 hθ.2)
    ((interpD_continuous f hf h1 h2 c D₁ D₀).intervalIntegrable 0 1)).symm

theorem interp_ftc_le (h0 : ∀ x, |f x| ≤ M) {θ : ℝ} (h0θ : 0 ≤ θ) (h1θ : θ ≤ 1) :
    interp f c D₁ D₀ θ - interp f c D₁ D₀ 0 =
      ∫ t in (0 : ℝ)..θ, ∫ q, interpD f c D₁ D₀ t q ∂(P2k m) :=
  (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h0θ
    (interp_continuous f hf h1 h2 c D₁ D₀ h0).continuousOn
    (fun t ht => interp_hasDeriv f hf h1 h2 c D₁ D₀ h0 ht.1 (lt_of_lt_of_le ht.2 h1θ))
    ((interpD_continuous f hf h1 h2 c D₁ D₀).intervalIntegrable 0 θ)).symm

/-- Increment bound: if the interpolation derivative is bounded by `B` on `[0,1]`,
then `|Ψ(θ) - Ψ(0)| ≤ B θ`. -/
theorem interp_inc_le (h0 : ∀ x, |f x| ≤ M) {B : ℝ}
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1, |∫ q, interpD f c D₁ D₀ t q ∂(P2k m)| ≤ B)
    {θ : ℝ} (h0θ : 0 ≤ θ) (h1θ : θ ≤ 1) :
    |interp f c D₁ D₀ θ - interp f c D₁ D₀ 0| ≤ B * θ := by
  rw [interp_ftc_le f hf h1 h2 c D₁ D₀ h0 h0θ h1θ, ← Real.norm_eq_abs]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := θ) (C := B)
    (f := fun t => ∫ q, interpD f c D₁ D₀ t q ∂(P2k m)) (fun t ht => by
      rw [Set.uIoc_of_le h0θ] at ht
      rw [Real.norm_eq_abs]; exact hB t ⟨ht.1.le, ht.2.trans h1θ⟩)
  rwa [sub_zero, abs_of_nonneg h0θ] at this

end InterpU

section InterpSecond
variable {m : ℕ}

/-- The second-order density `g(x) = ½ Σₐ [D²f(x)(D₁eₐ,D₁eₐ) - D²f(x)(D₀eₐ,D₀eₐ)]`, so that
`interpD f θ q = g(X_θ(q))`. -/
def interpG (f : (Fin (m + 1) → ℝ) → ℝ) (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (x : Fin (m + 1) → ℝ) : ℝ :=
  (∑ a, (fderiv ℝ (fderiv ℝ f) x (Matrix.mulVec D₁ (Pi.single a 1))
      (Matrix.mulVec D₁ (Pi.single a 1)) -
    fderiv ℝ (fderiv ℝ f) x (Matrix.mulVec D₀ (Pi.single a 1))
      (Matrix.mulVec D₀ (Pi.single a 1)))) / 2

theorem integral_interpD_eq (f : (Fin (m + 1) → ℝ) → ℝ) (c : Fin (m + 1) → ℝ)
    (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (θ : ℝ) :
    ∫ q, interpD f c D₁ D₀ θ q ∂(P2k m) = interp (interpG f D₁ D₀) c D₁ D₀ θ := rfl

/-- **Second-order Gaussian interpolation.** `E f(c+D₁ξ) - E f(c+D₀ζ)` equals the first-order
term `E g(c + D₀ζ)` (with `g = interpG f D₁ D₀`, i.e. `½ Σ Δⱼₗ E ∂ⱼₗ f`) up to `B/2`, where `B`
bounds the second interpolation derivative (the `¼ Σ Δ Δ E ∂⁴ f` term) on `[0,1]`. -/
theorem interp_second (f : (Fin (m + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 2 f) {M M' B : ℝ}
    (h1 : ∀ x, ‖fderiv ℝ f x‖ ≤ M) (h2 : ∀ x, ‖fderiv ℝ (fderiv ℝ f) x‖ ≤ M)
    (h0 : ∀ x, |f x| ≤ M) (c : Fin (m + 1) → ℝ) (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hg : ContDiff ℝ 2 (interpG f D₁ D₀))
    (hg1 : ∀ x, ‖fderiv ℝ (interpG f D₁ D₀) x‖ ≤ M')
    (hg2 : ∀ x, ‖fderiv ℝ (fderiv ℝ (interpG f D₁ D₀)) x‖ ≤ M')
    (hg0 : ∀ x, |interpG f D₁ D₀ x| ≤ M')
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG f D₁ D₀) c D₁ D₀ t q ∂(P2k m)| ≤ B) :
    |interp f c D₁ D₀ 1 - interp f c D₁ D₀ 0 - interp (interpG f D₁ D₀) c D₁ D₀ 0| ≤ B / 2 := by
  set g := interpG f D₁ D₀
  have hgc := interp_continuous g hg hg1 hg2 c D₁ D₀ hg0
  rw [interp_ftc f hf h1 h2 c D₁ D₀ h0]
  simp_rw [integral_interpD_eq]
  have e : (∫ θ in (0 : ℝ)..1, interp g c D₁ D₀ θ) - interp g c D₁ D₀ 0 =
      ∫ θ in (0 : ℝ)..1, (interp g c D₁ D₀ θ - interp g c D₁ D₀ 0) := by
    rw [intervalIntegral.integral_sub (hgc.intervalIntegrable 0 1) intervalIntegrable_const]
    simp
  rw [e, ← Real.norm_eq_abs]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, zero_le_one⟩)
  have hb := intervalIntegral.norm_integral_le_of_norm_le (a := 0) (b := 1) (μ := MeasureTheory.volume)
    (f := fun θ => interp g c D₁ D₀ θ - interp g c D₁ D₀ 0) (g := fun θ => B * θ)
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc fun θ hθ => by
      rw [Set.uIoc_of_le zero_le_one] at hθ
      rw [Real.norm_eq_abs]
      exact interp_inc_le g hg hg1 hg2 c D₁ D₀ hg0 hB hθ.1.le hθ.2)
    ((continuous_const.mul continuous_id).intervalIntegrable (μ := MeasureTheory.volume) 0 1)
  refine hb.trans (le_of_eq ?_)
  rw [intervalIntegral.integral_const_mul, integral_id]
  rw [abs_of_nonneg (by positivity)]
  ring

/-- The bilinear contraction `ψ ↦ ½ Σₐ [ψ(D₁eₐ)(D₁eₐ) - ψ(D₀eₐ)(D₀eₐ)]` as a continuous linear map. -/
def contrCLM (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    ((Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
  (2 : ℝ)⁻¹ • ∑ a, ((ContinuousLinearMap.apply ℝ ℝ (Matrix.mulVec D₁ (Pi.single a 1))).comp
      (ContinuousLinearMap.apply ℝ ((Fin (m + 1) → ℝ) →L[ℝ] ℝ) (Matrix.mulVec D₁ (Pi.single a 1))) -
    (ContinuousLinearMap.apply ℝ ℝ (Matrix.mulVec D₀ (Pi.single a 1))).comp
      (ContinuousLinearMap.apply ℝ ((Fin (m + 1) → ℝ) →L[ℝ] ℝ) (Matrix.mulVec D₀ (Pi.single a 1))))

theorem interpG_eq_comp (f : (Fin (m + 1) → ℝ) → ℝ) (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    interpG f D₁ D₀ = contrCLM D₁ D₀ ∘ fderiv ℝ (fderiv ℝ f) := by
  funext x
  simp only [interpG, contrCLM, Function.comp_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply, Finset.sum_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul]
  rw [div_eq_inv_mul]; congr 1

theorem norm_fderiv_eq_iter (h : (Fin (m + 1) → ℝ) → ℝ) (x : Fin (m + 1) → ℝ) :
    ‖fderiv ℝ h x‖ = ‖iteratedFDeriv ℝ 1 h x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 0), norm_iteratedFDeriv_zero]

theorem norm_fderiv2_eq_iter (h : (Fin (m + 1) → ℝ) → ℝ) (x : Fin (m + 1) → ℝ) :
    ‖fderiv ℝ (fderiv ℝ h) x‖ = ‖iteratedFDeriv ℝ 2 h x‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), ← norm_iteratedFDeriv_fderiv (n := 0),
    norm_iteratedFDeriv_zero]

theorem norm_iter_d2 (h : (Fin (m + 1) → ℝ) → ℝ) (n : ℕ) (x : Fin (m + 1) → ℝ) :
    ‖iteratedFDeriv ℝ n (fderiv ℝ (fderiv ℝ h)) x‖ = ‖iteratedFDeriv ℝ (n + 2) h x‖ := by
  rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]

theorem iter_comp_clm_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : F →L[ℝ] ℝ) {L : E → F} (hL : ContDiff ℝ 2 L) :
    ∃ C, 0 ≤ C ∧ ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (Φ ∘ L) x‖ ≤ C * ‖iteratedFDeriv ℝ n L x‖ :=
  ⟨‖Φ‖, norm_nonneg _, fun n hn x => by
    rw [Φ.iteratedFDeriv_comp_left hL.contDiffAt (by exact_mod_cast hn)]
    exact Φ.norm_compContinuousMultilinearMap_le _⟩

/-- **Second-order interpolation for smooth `f` with bounded derivatives.** If `f` is `C⁴` with
all derivatives of order `≤ 4` bounded (qualitatively, by any `K`), then
`|E f(c+D₁ξ) - E f(c+D₀ζ) - E g(c+D₀ζ)| ≤ B/2`, where `B` bounds the second interpolation
derivative on `[0,1]`. -/
theorem interp_second_smooth (f : (Fin (m + 1) → ℝ) → ℝ) (hf : ContDiff ℝ 4 f) {K B : ℝ}
    (hK : ∀ n ≤ 4, ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ K)
    (c : Fin (m + 1) → ℝ) (D₁ D₀ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |∫ q, interpD (interpG f D₁ D₀) c D₁ D₀ t q ∂(P2k m)| ≤ B) :
    |interp f c D₁ D₀ 1 - interp f c D₁ D₀ 0 - interp (interpG f D₁ D₀) c D₁ D₀ 0| ≤ B / 2 := by
  have hL : ContDiff ℝ 2 (fderiv ℝ (fderiv ℝ f)) :=
    (hf.fderiv_right (m := 3) (by norm_num)).fderiv_right (m := 2) (by norm_num)
  have hg : ContDiff ℝ 2 (interpG f D₁ D₀) := by
    rw [interpG_eq_comp]; exact (contrCLM D₁ D₀).contDiff.comp hL
  obtain ⟨C, hC0, hC⟩ := iter_comp_clm_bound (contrCLM D₁ D₀) hL
  have hgn : ∀ n ≤ 2, ∀ x, ‖iteratedFDeriv ℝ n (interpG f D₁ D₀) x‖ ≤ C * K := by
    intro n hn x
    rw [interpG_eq_comp]
    refine (hC n hn x).trans (mul_le_mul_of_nonneg_left ?_ hC0)
    rw [norm_iter_d2]; exact hK _ (by omega) x
  refine interp_second f (hf.of_le (by exact_mod_cast (by norm_num : (2:ℕ) ≤ 4))) (M := K) (M' := C * K)
    (fun x => (norm_fderiv_eq_iter f x).trans_le (hK 1 (by norm_num) x))
    (fun x => (norm_fderiv2_eq_iter f x).trans_le (hK 2 (by norm_num) x))
    (fun x => by
      have := hK 0 (by norm_num) x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this)
    c D₁ D₀ hg
    (fun x => (norm_fderiv_eq_iter _ x).trans_le (hgn 1 (by norm_num) x))
    (fun x => (norm_fderiv2_eq_iter _ x).trans_le (hgn 2 (by norm_num) x))
    (fun x => by
      have := hgn 0 (by norm_num) x
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at this) hB

end InterpSecond

end Section811
end OrdinaryWildThreeHalves
