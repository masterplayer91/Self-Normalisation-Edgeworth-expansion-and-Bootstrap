import Translation

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.GrowingGaussian

def gMass (I:Set ℝ) (y:ℝ) := (gaussianReal y 1).real I
def gd (I:Set ℝ) (m:ℕ) := iteratedDeriv m (gMass I)

theorem gd_deriv {I:Set ℝ} (hI:MeasurableSet I) (m:ℕ) (t:ℝ) :
    HasDerivAt (gd I m) (gd I (m+1) t) t := by
  have e : gMass I=translatedMass I := funext fun t=>(translatedMass_gaussian hI t).symm
  simp only [gd,e,translation_derivative]
  exact translatedKernel_integral_deriv I m t

def back (s:ℝ) (I:Set ℝ) := (fun x:ℝ=>x+s) ⁻¹' I

theorem gaussian_shift {I:Set ℝ} (hi:MeasurableSet I) (s t:ℝ) :
    gMass (back s I) t=gMass I (t+s) := by
  unfold gMass back Measure.real
  rw [←gaussianReal_map_add_const,Measure.map_apply (measurable_id'.add_const _) hi]

theorem gd_shift {I:Set ℝ} (hi:MeasurableSet I) (s:ℝ) (m:ℕ) :
    gd (back s I) m 0=gd I m s := by
  have e : gMass (back s I)=fun t=>gMass I (t+s) := funext (gaussian_shift hi s)
  simp [gd,e,iteratedDeriv_comp_add_const]

/-- Uniform tilt bound used for differentiating the distribution of the
mixture, including mixing distributions without finite moments. -/
def derivMajorant (m:ℕ) := ∫x,|GaussianSymbols.wick m x| ∂normal

private theorem wick_int_global (m:ℕ) : Integrable (GaussianSymbols.wick m) normal := by
  have sq:=GaussianSymbols.wick_orthogonal m m
  simp at sq
  have hi : Integrable (fun x=>GaussianSymbols.wick m x*GaussianSymbols.wick m x) normal := by
    by_contra hn;rw [integral_undef hn] at sq
    have := (show (0:ℝ)<m.factorial by exact_mod_cast Nat.factorial_pos m);linarith
  have c : ∀j:ℕ,Continuous (GaussianSymbols.wick j) := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      cases j with
      | zero=>exact continuous_const
      | succ j=>
        cases j with
        | zero=>exact continuous_id
        | succ j=>exact (continuous_id.mul (ih _ (by omega))).sub (continuous_const.mul (ih _ (by omega)))
  exact ((memLp_two_iff_integrable_sq (c m).aestronglyMeasurable).2 (by simpa [pow_two] using hi)).integrable (by norm_num)

theorem gd_majorant {I:Set ℝ} (hi:MeasurableSet I) (m:ℕ) (s:ℝ) :
    |gd I m s|≤derivMajorant m := by
  rw [←gd_shift hi s m]
  have e : gMass (back s I)=translatedMass (back s I) :=
    funext fun t=>(translatedMass_gaussian ((measurable_id'.add_const s) hi) t).symm
  simp only [gd,e,translation_derivative,translatedKernel,sub_zero,zero_mul,zero_pow (by decide : 2≠0),
    zero_div,exp_zero,mul_one]
  have A:=norm_integral_le_integral_norm (μ:=normal.restrict (back s I)) (GaussianSymbols.wick m)
  simp only [Real.norm_eq_abs] at A
  exact A.trans (setIntegral_le_integral (wick_int_global m).abs (ae_of_all _ fun x=>abs_nonneg _))

private theorem shift_budget {p:ℕ} (hp:0<p) (I:Fin p→Set ℝ) (hI:∀i,MeasurableSet (I i)) (s:Fin p→ℝ) (m:ℕ) :
    let L:=1+log p
    (∑v:Fin p→Fin (m+1) with (∑i,((v i):ℕ))=m,
        ∏i,|gd (I i) (v i) (s i)| * taylorWeight (v i) (safeRadius L)) ≤
      sqrt (∏i,gMass (I i) (s i))*exp 4 := by
  have H:=tensor_translation_derivative_bound hp m (fun i=>back (s i) (I i))
    (fun i=>(measurable_id'.add_const _) (hI i))
  dsimp only at H ⊢
  change (∑v:Fin p→Fin (m+1) with (∑i,((v i):ℕ))=m,
      ∏i,|gd (back (s i) (I i)) (v i) 0| * _) ≤ sqrt (∏i,gMass (back (s i) (I i)) 0)*exp 4 at H
  simpa only [gd_shift (hI _),gaussian_shift (hI _),zero_add] using H

def derivProduct {p:ℕ} (I:Fin p→Set ℝ) (a:Fin p→ℕ) (s:Fin p→ℝ) :=
    ∏i,gd (I i) (a i) (s i)

theorem derivProduct_bound {p:ℕ} (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i))
    (a:Fin p→ℕ) (s:Fin p→ℝ) : |derivProduct I a s|≤∏i,derivMajorant (a i) := by
  unfold derivProduct;rw [Finset.abs_prod]
  exact Finset.prod_le_prod (fun i _=>abs_nonneg _) (fun i _=>gd_majorant (hi i) _ _)

theorem derivProduct_integrable {p:ℕ} {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i)) (a:Fin p→ℕ) (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i)) :
    Integrable (fun x=>derivProduct I a (fun i=>Y i x)) μ := by
  apply (integrable_const (∏i,derivMajorant (a i))).mono'
  · apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod;intro i _
    exact ((continuous_iff_continuousAt.mpr fun t=>(gd_deriv (hi i) _ t).continuousAt).measurable).comp (me i)
  · exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact derivProduct_bound I hi a _

/-- Unfreezing the Gaussian independent component. The coefficients here
are integrated signed products of the actual iterated derivatives. The
mixing distribution and the dependence between the translations are arbitrary. -/
theorem mixture_translation_budget {p:ℕ} (hp:0<p) {Ω:Type*} [MeasurableSpace Ω]
    (μ:Measure Ω) [IsProbabilityMeasure μ] (I:Fin p→Set ℝ) (hi:∀i,MeasurableSet (I i))
    (Y:Fin p→Ω→ℝ) (me:∀i,Measurable (Y i)) (m:ℕ) :
    let L:=1+log p
    (∑v:Fin p→Fin (m+1) with (∑i,((v i):ℕ))=m,
      |∫x,derivProduct I (fun i=>v i) (fun i=>Y i x) ∂μ| *
        (∏i,taylorWeight (v i) (safeRadius L))) ≤
      sqrt (∫x,∏i,gMass (I i) (Y i x) ∂μ)*exp 4 := by
  intro L
  let V:Finset (Fin p→Fin (m+1)):=Finset.univ.filter (fun v=> (∑i,((v i):ℕ))=m)
  let F (v:Fin p→Fin (m+1)) (x:Ω):=derivProduct I (fun i=>v i) (fun i=>Y i x)
  let W (v:Fin p→Fin (m+1)):=∏i,taylorWeight (v i) (safeRadius L)
  let B (x:Ω):=∏i,gMass (I i) (Y i x)
  let U (x:Ω):=∑v∈V,|F v x| * W v
  have w0 (v:Fin p→Fin (m+1)) : 0≤W v := by
    apply Finset.prod_nonneg;intro i _
    unfold taylorWeight safeRadius;positivity
  have fi (v:Fin p→Fin (m+1)) : Integrable (F v) μ := derivProduct_integrable μ I hi _ Y me
  have ui : Integrable U μ := integrable_finset_sum _ fun v _=>(fi v).abs.mul_const _
  have b0 (x:Ω) : 0≤B x := Finset.prod_nonneg (fun _ _=> ENNReal.toReal_nonneg)
  have m0 (i:Fin p) (x:Ω) : gMass (I i) (Y i x) ≤ 1 := by
    have h:=measureReal_mono (μ:=gaussianReal (Y i x) 1) (Set.subset_univ (I i));simpa [gMass] using h
  have b1 (x:Ω) : B x≤1 := by simpa [B] using
    (Finset.prod_le_prod (s:=Finset.univ) (fun _ _=> ENNReal.toReal_nonneg : ∀i∈Finset.univ,0≤gMass (I i) (Y i x))
      (fun i _=>m0 i x))
  have bm : Measurable B := by
    apply Finset.measurable_prod;intro i _
    have c : Continuous (gd (I i) 0) := continuous_iff_continuousAt.mpr (fun t=>(gd_deriv (hi i) _ t).continuousAt)
    simpa [gd] using c.measurable.comp (me i)
  have bs : MemLp (fun x=>sqrt (B x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq ((Real.continuous_sqrt.measurable.comp bm).aestronglyMeasurable)).2
    change Integrable (fun x=>(sqrt (B x))^2) μ
    simp_rw [Real.sq_sqrt (b0 _)]
    exact (integrable_const (1:ℝ)).mono' bm.aestronglyMeasurable (ae_of_all _ fun x=>by rw [Real.norm_of_nonneg (b0 x)];exact b1 x)
  have ub (x:Ω) : U x ≤ exp 4 * (1*sqrt (B x)) := by
    have h:=shift_budget hp I hi (fun i=>Y i x) m
    dsimp only at h; simpa only [U,V,F,W,derivProduct,B,Finset.abs_prod,←Finset.prod_mul_distrib,one_mul,mul_comm (exp 4)] using h
  have ih := LocalGaussian.unfreeze μ U (fun _=>1) B (exp 4) (exp_pos _).le ui (memLp_const 1) bs
    (ae_of_all _ fun _=>by norm_num) (ae_of_all _ b0) (ae_of_all _ ub)
  simp only [one_pow,integral_const,measureReal_univ_eq_one,one_smul,sqrt_one,one_mul] at ih
  change (∑v∈V,|∫x,F v x ∂μ| * W v)≤_
  calc
    _ ≤ ∑v∈V,(∫x,|F v x| ∂μ)*W v := by
      apply Finset.sum_le_sum;intro v _
      apply mul_le_mul_of_nonneg_right _ (w0 v)
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=μ) (F v)
    _ = ∫x,U x ∂μ := by
      rw [integral_finset_sum];swap;exact fun v _=>(fi v).abs.mul_const _
      exact Finset.sum_congr rfl (fun v _=>(integral_mul_const _ _).symm)
    _ ≤ _ := by simpa only [B,mul_comm (exp 4)] using ih

end SelfNormalized.GrowingGaussian
