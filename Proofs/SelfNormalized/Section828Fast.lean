import SelfNormalized.Section826NoiseLaw
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}

variable {X:Type*} [MeasurableSpace X] {μ:Measure X} [IsProbabilityMeasure μ]
variable {ι:Type} [Fintype ι] {Z:X→ℂ} {Y:X→(ι→ℝ)}
  {f k:(ι→ℝ)→ℂ} {K:(ι→ℝ)→ℝ} {C A:ℝ}

def dualPhase (v y:ι→ℝ):ℂ:=Complex.exp (↑(∑j,v j*y j:ℝ)*Complex.I)

theorem phase_norm (v y:ι→ℝ):‖dualPhase v y‖=1:=Complex.norm_exp_ofReal_mul_I _

theorem phase_plus (v y w:ι→ℝ):dualPhase v (y+w)=dualPhase v y * dualPhase v w:=by
  simp only [dualPhase,Pi.add_apply,mul_add,Finset.sum_add_distrib,Complex.ofReal_add,
    add_mul,Complex.exp_add]

/-- A Fourier bound uniform in the nuisance frequencies controls every
translate of the smoothing density. -/
theorem phase_kernel (zm:Measurable Z) (zi:Integrable Z μ) (ym:Measurable Y)
    (km:Measurable k) (ki:Integrable k)
    (inv:∀y,(∫v,k v * dualPhase v y)=(K y:ℂ))
    (cf:∀v,‖∫x,Z x*dualPhase v (Y x) ∂μ‖≤A) (w:ι→ℝ):
    ‖∫x,Z x*(K (Y x + w):ℂ) ∂μ‖≤(∫v,‖k v‖)*A:=by
  let F:=fun x v=> Z x * (k v * dualPhase v (Y x + w))
  have m:Measurable (Function.uncurry F):=by
    unfold Function.uncurry F dualPhase
    fun_prop
  have i:Integrable (Function.uncurry F) (μ.prod volume):=by
    refine (zi.norm.mul_prod ki.norm).mono' m.aestronglyMeasurable ?_
    filter_upwards with y
    simp only [Function.uncurry,F,norm_mul,phase_norm,mul_one,le_refl]
  have e (x:X):Z x*(K (Y x+w):ℂ)=∫v,F x v:=by
    rw [←inv,←integral_const_mul]
  simp_rw [e]
  rw [integral_integral_swap i]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono i.integral_prod_right.norm (ki.norm.mul_const A) ?_).trans_eq (integral_mul_const _ _))
  intro v
  change ‖∫x,F x v ∂μ‖≤‖k v‖*A
  have q (x:X):F x v=(k v*dualPhase v w)*(Z x*dualPhase v (Y x)):=by
    unfold F; rw [phase_plus];ring
  simp_rw [q]
  rw [integral_const_mul,norm_mul,norm_mul,phase_norm,mul_one]
  exact mul_le_mul_of_nonneg_left (cf _) (norm_nonneg _)

theorem phase_cutoff (kn:∀v,‖k v‖≤1) (ki:Integrable k)
    (cut:∀v, (m:ℝ)^4≤‖v‖→k v=0):
    (∫v,‖k v‖)≤volume.real (Metric.closedBall (0:ι→ℝ) ((m:ℝ)^4)):=by
  let S:=Metric.closedBall (0:ι→ℝ) ((m:ℝ)^4)
  have sm:MeasurableSet S:=Metric.isClosed_closedBall.measurableSet
  have st:Integrable (S.indicator (fun _=>(1:ℝ))) volume:=by
    exact (integrable_indicator_iff sm).mpr (integrableOn_const.mpr (Or.inr (isCompact_closedBall _ _).measure_lt_top))
  refine (integral_mono ki.norm st ?_).trans_eq ?_
  · intro v
    by_cases hv:v∈S
    · rw [Set.indicator_of_mem hv];exact kn v
    rw [Set.indicator_of_not_mem hv]
    have big:(m:ℝ)^4<‖v‖:=by simpa [S,Metric.mem_closedBall] using hv
    simp [cut v big.le]
  rw [integral_indicator sm,setIntegral_const,smul_eq_mul,mul_one]

end SelfNormalized.TwoRunBounds.Pop
end
