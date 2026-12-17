import Self_Normalized_Bootstrap
open MeasureTheory ProbabilityTheory Set Real Filter
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.GaussianAnalytic

abbrev V (k : ℕ) := Fin k → ℂ

private def ker {k : ℕ} (d : ℕ) (f : V k →L[ℂ] ℂ) : V k [×d]→L[ℂ] ℂ :=
  (ContinuousMultilinearMap.mkPiRing ℂ (Fin d) ((d.factorial:ℂ)⁻¹)).compContinuousLinearMap (fun _ => f)

private theorem ker_cont {k : ℕ} (d : ℕ) : Continuous (ker (k:=k) d) :=
  ((ContinuousMultilinearMap.mkPiRing ℂ (Fin d) ((d.factorial:ℂ)⁻¹)).compContinuousLinearMapLRight (E:=fun _=>V k)).cont.comp (continuous_pi fun _ => continuous_id)

private theorem ker_bound {k:ℕ} (d : ℕ) (f : V k →L[ℂ] ℂ) : ‖ker d f‖ ≤ ‖f‖^d / d.factorial := by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans_eq
  simp [ContinuousMultilinearMap.norm_mkPiRing,div_eq_inv_mul]

private theorem ker_eval {k:ℕ} (d : ℕ) (f : V k →L[ℂ] ℂ) (z:V k) :
    ker d f (fun _ => z) = (f z)^d / d.factorial := by
  simp [ker,ContinuousMultilinearMap.mkPiRing_apply,div_eq_inv_mul,mul_comm]

/-- A joint Fréchet-analytic complex Laplace transform, under all absolute exponential moments
of the continuous linear functional in the integrand. No analytic hypothesis on the integral. -/
theorem analytic_laplace {k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Ω → (V k →L[ℂ] ℂ)) (am : StronglyMeasurable A)
    (mom : ∀ r:ℝ, 0≤r → Integrable (fun x=>Real.exp (r*‖A x‖)) μ) :
    AnalyticOnNhd ℂ (fun z : V k => ∫ x, Complex.exp (A x z) ∂μ) univ := by
  let K : FormalMultilinearSeries ℂ (V k) ℂ := fun d => ∫ x,ker d (A x) ∂μ
  have km d : StronglyMeasurable (fun x => ker d (A x)) := (ker_cont d).comp_stronglyMeasurable am
  have ki d : Integrable (fun x => ker d (A x)) μ := by
    apply (mom 1 zero_le_one).mono' (km d).aestronglyMeasurable;apply ae_of_all;intro x
    simpa using (ker_bound d (A x)).trans (Real.pow_div_factorial_le_exp _ (norm_nonneg (A x)) d)
  have rk : (⊤:ℝ≥0∞) ≤ K.radius := by
    apply ENNReal.le_of_forall_nnreal_lt;intro r _
    apply K.le_radius_of_bound (∫ x,Real.exp ((r:ℝ)*‖A x‖) ∂μ)
    intro d
    apply (mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg r.2 d)).trans
    rw [←integral_mul_const]
    apply integral_mono ((ki d).norm.mul_const _) (mom r r.2);intro x
    apply (mul_le_mul_of_nonneg_right (ker_bound d (A x)) (pow_nonneg r.2 d)).trans
    have p := Real.pow_div_factorial_le_exp _ (mul_nonneg r.2 (norm_nonneg (A x))) d
    rw [mul_pow] at p;convert p using 1;ring
  have P : HasFPowerSeriesOnBall (fun z:V k=>∫ x,Complex.exp (A x z) ∂μ) K 0 ⊤ := by
    refine ⟨rk,by simp,?_⟩
    intro z _;rw [zero_add]
    let B := fun d : ℕ => fun x => (‖z‖*‖A x‖)^d / (d.factorial:ℝ)
    have realExp (y:ℝ) : HasSum (fun n:ℕ=>y^n/n.factorial) (Real.exp y) := by
      rw [Real.exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div];exact (NormedSpace.expSeries_div_summable ℝ _).hasSum
    have complexExp (y:ℂ) : HasSum (fun n:ℕ=>y^n/n.factorial) (Complex.exp y) := by
      rw [Complex.exp_eq_exp_ℂ,NormedSpace.exp_eq_tsum_div];exact (NormedSpace.expSeries_div_summable ℂ _).hasSum
    have h := hasSum_integral_of_dominated_convergence (μ:=μ)
      (F:=fun d x => (A x z)^d/(d.factorial:ℂ)) (f:=fun x=>Complex.exp (A x z)) (bound:=B)
      (fun d => by exact ((((ContinuousLinearMap.apply ℂ ℂ z).continuous.comp_stronglyMeasurable am).measurable.pow_const d).div_const _).aestronglyMeasurable)
      (fun d => ae_of_all _ (fun x=>by
        dsimp only [B];rw [norm_div,norm_pow];simp only [Complex.norm_natCast]
        apply div_le_div_of_nonneg_right _ (by positivity);apply pow_le_pow_left₀ (norm_nonneg _)
        simpa [mul_comm] using (A x).le_opNorm z))
      (ae_of_all _ (fun x => (realExp (‖z‖*‖A x‖)).summable))
      (by dsimp only [B];simp_rw [(realExp _).tsum_eq];exact mom _ (norm_nonneg z))
      (ae_of_all _ (fun x => complexExp (A x z)))
    convert h using 1;ext d;change (∫ x,ker d (A x) ∂μ) (fun _=>z)=_
    rw [ContinuousMultilinearMap.integral_apply (ki d)];simp only [ker_eval]
  intro z _;exact P.analyticAt_of_mem (by simp)

private def shift {k : ℕ} (x:Fin k→ℝ) : V k →L[ℂ] ℂ :=
  ∑ j, (x j : ℂ) • ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin k=>ℂ) j

private theorem shift_eval {k:ℕ} (x:Fin k→ℝ) (z:V k) :
    shift x z = ∑ j,(x j : ℂ)*z j := by simp [shift,smul_eq_mul,ContinuousLinearMap.sum_apply]

private theorem shift_cont {k:ℕ} : Continuous (shift (k:=k)) := by
  unfold shift;apply continuous_finset_sum;intro j _;exact (Complex.continuous_ofReal.comp (continuous_apply j)).smul continuous_const

private theorem shift_bound {k:ℕ} (x:Fin k→ℝ) : ‖shift x‖ ≤ ∑ j, |x j| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _=>abs_nonneg _)
  intro z;rw [shift_eval,Finset.sum_mul];apply (norm_sum_le ..).trans
  apply Finset.sum_le_sum;intro j _;rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (abs_nonneg _)

private theorem normal_exp_moment (r:ℝ) : Integrable (fun x:ℝ=>Real.exp (r*x)) (gaussianReal 0 1) := by
  have he : (∫ x:ℝ,Real.exp (r*x) ∂gaussianReal 0 1)= Real.exp (r^2/2) := by
    simpa [mgf] using (mgf_gaussianReal (X:=id) (p:=gaussianReal 0 1) (μ:=0) (v:=1) (by simp) r)
  by_contra hn;rw [integral_undef hn] at he;exact (Real.exp_ne_zero _).symm he

/-- The Wick-weighted probability of an arbitrary measurable event under the product
standard Gaussian is jointly entire, including in dimension zero. No regularity of the
boundary of the event is required. -/
theorem gaussian_wick {k:ℕ} (E : Set (Fin k→ℝ)) :
    AnalyticOnNhd ℂ (fun z:V k=> ∫ x in E,Complex.exp (∑ j,(z j * (x j : ℂ) - z j^2/2))
      ∂Measure.pi (fun _ : Fin k=>gaussianReal 0 1)) univ := by
  let γ := Measure.pi (fun _ : Fin k=>gaussianReal 0 1)
  have mA : StronglyMeasurable (shift (k:=k)) := shift_cont.stronglyMeasurable
  have moments (r:ℝ) (hr : 0≤r) : Integrable (fun x:Fin k→ℝ=>Real.exp (r*‖shift x‖)) γ := by
    have i1 : Integrable (fun x:ℝ=>Real.exp (r*|x|)) (gaussianReal 0 1) :=
      integrable_exp_mul_abs (X:=id) (normal_exp_moment r) (normal_exp_moment (-r))
    let ms : (i:Fin k) → MeasureSpace ℝ := fun _=>⟨gaussianReal 0 1⟩
    have ip : Integrable (fun x:Fin k→ℝ=>∏ j,Real.exp (r*|x j|)) γ :=
      @Integrable.fintype_prod_dep ℝ _ (Fin k) _ (fun _=>ℝ) (fun _ (x:ℝ)=>Real.exp (r*|x|)) ms (fun _=>inferInstanceAs (SigmaFinite (gaussianReal 0 1))) fun _=>i1
    apply ip.mono' ((continuous_const.mul shift_cont.norm).rexp.aestronglyMeasurable);apply ae_of_all;intro x
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),←Real.exp_sum,←Finset.mul_sum];exact Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (shift_bound x) hr)
  have hol := analytic_laplace (γ.restrict E) shift mA (fun r hr => (moments r hr).integrableOn)
  intro z _
  have Q : AnalyticAt ℂ (fun u:V k=>Complex.exp (-(∑ j,u j^2/2))) z := by
    apply AnalyticAt.cexp';apply AnalyticAt.neg;apply Finset.analyticAt_sum;intro j _
    have hj := (ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _ : Fin k=>ℂ) j).analyticAt z
    simpa [div_eq_mul_inv] using (hj.pow 2).mul (show AnalyticAt ℂ (fun _:V k=>(2:ℂ)⁻¹) z from analyticAt_const)
  have eq (u : V k) : (∫ x in E,Complex.exp (∑ j,(u j*(x j:ℂ)-u j^2/2)) ∂γ)=
      Complex.exp (-(∑ j,u j^2/2))*(∫ x in E,Complex.exp (shift x u) ∂γ) := by
    rw [←integral_const_mul];apply integral_congr_ae;apply ae_of_all;intro x
    dsimp only; rw [←Complex.exp_add,shift_eval,Finset.sum_sub_distrib];congr 1
    rw [add_comm,←sub_eq_add_neg];congr 1;apply Finset.sum_congr rfl;intro j _;ring
  exact (Q.mul (hol z (mem_univ z))).congr (by filter_upwards with u;exact (eq u).symm)

/-- On the real subspace the entire Wick transform is exactly the mass of the translated
Gaussian event; this fixes the direction of all translation derivatives. -/
theorem real_trace {k:ℕ} (E : Set (Fin k→ℝ)) (mE : MeasurableSet E) (h:Fin k→ℝ) :
    (∫ x in E,Complex.exp (∑ j,((h j:ℂ) * (x j:ℂ) - (h j:ℂ)^2/2)) ∂ShiftedInversion.freq k) =
      ((ShiftedInversion.freq k).real {g | h+g∈E}:ℂ) := by
  rw [ShiftedInversion.translated_mass h E mE,←integral_complex_ofReal];apply integral_congr_ae;apply ae_of_all;intro x
  dsimp only;rw [ShiftedInversion.likelihood,Complex.ofReal_exp];apply congrArg Complex.exp
  simp only [ShiftedInversion.dot,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,Finset.sum_sub_distrib,Finset.sum_div,pow_two]

end SelfNormalized.GaussianAnalytic
end
