import SelfNormalized.Section827JoinPrice
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop

/-- The first array fits the cutoff. The second, independent, array supplies the tested rank. -/
def independentCoverage (P:RowLaw p) (n:ℕ) (a:ℝ):ℝ:=
  ((sample P n).prod (sample P n)).real
    {z|rawRank z.2≤(8*runQuantile runOneLaw z.1 a-5*runQuantile runTwoLaw z.1 a)/3}

theorem independent_law (P:RowLaw p) (n:ℕ) (ap:0<a) (au:a<1):
    Integrable (fun x=>cdf P n (a-displacement a x)) (sample P n) ∧
    independentCoverage P n a=∫x,cdf P n (a-displacement a x) ∂sample P n:=by
  let Q:=sample P n
  let E:={z:Rows n p×Rows n p|rawRank z.2≤a-displacement a z.1}
  have em:MeasurableSet E:=measurableSet_le (raw_rank_measurable.comp measurable_snd)
    (measurable_const.sub ((disp_meas ap au).comp measurable_fst))
  have eq:independentCoverage P n a=(Q.prod Q).real E:=by
    simp only [E,displacement,sub_sub_cancel];rfl
  have mm:=measurable_measure_prodMk_left (ν:=Q) em
  have m:Measurable (fun x:Rows n p=>cdf P n (a-displacement a x)):=mm.ennreal_toReal
  constructor
  · refine (integrable_const (1:ℝ)).mono' m.aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤cdf P n _ from measureReal_nonneg)]
    exact measureReal_le_one
  rw [eq]
  unfold Measure.real
  rw [Measure.prod_apply em]
  exact (integral_toReal (μ:=Q) mm.aemeasurable
    (Filter.Eventually.of_forall fun _=>measure_lt_top _ _)).symm

theorem independent_estimate (P:RowLaw p) (n:ℕ) (ep:0<η)
    (ha:a∈Icc η (1-η)) (cn:0≤C)
    (var:∀s∈Icc (η/2) (1-η/2),∀t∈Icc (η/2) (1-η/2),
      |(cdf P n s-s)-(cdf P n t-t)|≤C/(n:ℝ)^2+(s-t)^2):
    |independentCoverage P n a-a|≤C/(n:ℝ)^2+outerPrice η * excess P n a:=by
  have ap:=ep.trans_le ha.1
  have au:a<1:=by linarith [ha.2]
  obtain ⟨i,eq⟩:=independent_law P n ap au
  obtain ⟨j,k⟩:=disp_int P ap au n
  let e:=fun x:Rows n p=>cdf P n (a-displacement a x)-cdf P n a+displacement a x
  have op:1≤outerPrice η:=le_add_of_nonneg_right (by positivity)
  have v:∀x:Rows n p,|e x|≤C/(n:ℝ)^2+outerPrice η*displacement a x^2:=by
    intro x
    let s:=a-displacement a x
    have l:e x=(cdf P n s-s)-(cdf P n a-a):=by unfold e s;ring
    have r:(s-a)^2=displacement a x^2:=by simp [s]
    rw [l]
    by_cases hs:s∈Icc (η/2) (1-η/2)
    · have g:=var s hs a ⟨by linarith [ha.1],by linarith [ha.2]⟩
      rw [r] at g
      exact g.trans (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg _) op))
    have g:=outside_price ep ha hs (by simp only [s,sub_sub_cancel];exact disp_le ap au x) P n
    rw [r] at g
    exact g.trans (le_add_of_nonneg_left (by positivity))
  have d:Integrable (fun x=>cdf P n (a-displacement a x)-cdf P n a) (sample P n):=
    i.sub (integrable_const _)
  have z:Integrable e (sample P n):=d.add j
  let Q:=sample P n
  have f:|(∫x,e x ∂Q)|≤C/(n:ℝ)^2+outerPrice η*(∫x,displacement a x^2 ∂Q):=by
    refine abs_integral_le_integral_abs.trans ((integral_mono z.abs
      ((integrable_const _).add (k.const_mul (outerPrice η))) v).trans_eq ?_)
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) (k.const_mul _),integral_const,
      measureReal_univ_eq_one,one_smul,integral_const_mul]
  have identity:independentCoverage P n a-a=
      (∫x,e x ∂Q)+(cdf P n a-a-expectedMove P n a):=by
    unfold e expectedMove Q
    rw [eq,integral_add d j,integral_sub i (integrable_const _),integral_const,
      measureReal_univ_eq_one,one_smul]
    ring
  rw [identity]
  refine (abs_add_le ..).trans ((add_le_add f
    (le_mul_of_one_le_left (abs_nonneg _) op)).trans_eq ?_)
  unfold excess Q
  ring

#print axioms independent_estimate
end Pop

end SelfNormalized.TwoRunBounds
end
