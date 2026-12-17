import FittedCritical
import GaussianAnalytic
open MeasureTheory Real Set Filter
open scoped ENNReal Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
private def monKernel (d:ℕ)(f:E→L[ℝ]ℝ):E[×d]→L[ℝ]ℝ:=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin d) ((d.factorial:ℝ)⁻¹)).compContinuousLinearMap (fun _=>f)
private theorem mon_cont (d:ℕ):Continuous (monKernel (E:=E) d):=
  ((ContinuousMultilinearMap.mkPiRing ℝ (Fin d) ((d.factorial:ℝ)⁻¹)).compContinuousLinearMapLRight (E:=fun _=>E)).cont.comp (continuous_pi fun _=>continuous_id)
private theorem mon_bound (d:ℕ)(f:E→L[ℝ]ℝ):‖monKernel d f‖≤‖f‖^d/d.factorial:=by
  apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le ..).trans_eq
  simp [ContinuousMultilinearMap.norm_mkPiRing,div_eq_inv_mul]
private theorem mon_eval (d:ℕ)(f:E→L[ℝ]ℝ)(z:E):monKernel d f (fun _=>z)=(f z)^d/d.factorial:=by
  simp [monKernel,ContinuousMultilinearMap.mkPiRing_apply,div_eq_inv_mul,mul_comm]

/-- A *single* exponential moment proves local, real, finite-dimensional
Fréchet analyticity. In the application the exponential moment is taken
under the Gaussian auxiliary measure, never under the observation law. -/
theorem analytic_laplace_unit {Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)
    (A:Ω→(E→L[ℝ]ℝ))(am:StronglyMeasurable A)(mom:Integrable (fun x=>exp ‖A x‖) μ):
    AnalyticAt ℝ (fun z:E=>∫x,exp (A x z) ∂μ) 0:=by
  let K:FormalMultilinearSeries ℝ E ℝ:=fun d=>∫x,monKernel d (A x) ∂μ
  have km d:StronglyMeasurable (fun x=>monKernel d (A x)):=(mon_cont d).comp_stronglyMeasurable am
  have ki d:Integrable (fun x=>monKernel d (A x)) μ:=by
    apply mom.mono' (km d).aestronglyMeasurable;apply ae_of_all;intro x
    exact (mon_bound d (A x)).trans (pow_div_factorial_le_exp _ (norm_nonneg _) d)
  have rk:(1:ℝ≥0∞)≤K.radius:=by
    apply K.le_radius_of_bound (r:=1) (∫x,exp ‖A x‖ ∂μ)
    intro d;simp only [NNReal.coe_one,one_pow,mul_one]
    apply (norm_integral_le_integral_norm _).trans
    exact integral_mono (ki d).norm mom (fun x=>(mon_bound d (A x)).trans (pow_div_factorial_le_exp _ (norm_nonneg _) d))
  have P:HasFPowerSeriesOnBall (fun z:E=>∫x,exp (A x z) ∂μ) K 0 1:=by
    refine ⟨rk,by norm_num,?_⟩
    intro z hz;rw [zero_add]
    have he:‖z‖ₑ<1:=by simpa using hz
    have rz:‖z‖<1:=by have q:=ENNReal.toReal_lt_toReal (a:=‖z‖ₑ) (b:=1) (by simp) (by simp);simpa using q.mpr he
    let B:=fun d:ℕ=>fun x=>(‖z‖*‖A x‖)^d/(d.factorial:ℝ)
    have ex (y:ℝ):HasSum (fun n:ℕ=>y^n/n.factorial) (Real.exp y):=by
      rw [exp_eq_exp_ℝ,NormedSpace.exp_eq_tsum_div];exact (NormedSpace.expSeries_div_summable ℝ _).hasSum
    have h:=hasSum_integral_of_dominated_convergence (μ:=μ)
      (F:=fun d x=>(A x z)^d/(d.factorial:ℝ)) (f:=fun x=>exp (A x z)) (bound:=B)
      (fun d=>((((ContinuousLinearMap.apply ℝ ℝ z).continuous.comp_stronglyMeasurable am).measurable.pow_const d).div_const _).aestronglyMeasurable)
      (fun d=>ae_of_all _ (fun x=>by
        dsimp only [B];rw [norm_div,norm_pow];simp only [Real.norm_natCast]
        apply div_le_div_of_nonneg_right _ (by positivity);apply pow_le_pow_left₀ (norm_nonneg _)
        simpa [mul_comm] using (A x).le_opNorm z))
      (ae_of_all _ (fun x=>(ex _).summable))
      (by dsimp only [B];simp_rw [(ex _).tsum_eq]
          apply mom.mono' ((measurable_const.mul am.measurable.norm).exp.aestronglyMeasurable)
          apply ae_of_all;intro x;rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
          exact exp_le_exp.2 (mul_le_of_le_one_left (norm_nonneg _) rz.le))
      (ae_of_all _ (fun x=>ex _))
    convert h using 1;ext d;change (∫x,monKernel d (A x) ∂μ) (fun _=>z)=_
    rw [ContinuousMultilinearMap.integral_apply (ki d)];simp only [mon_eval]
  exact P.analyticAt

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.analytic_laplace_unit
