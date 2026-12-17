import SelfNormalized.Section827JoinDesign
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

theorem raw_range (x:Rows n p):0≤rawRank x ∧ rawRank x≤1:=by
  unfold rawRank cubeRank
  split <;> exact ⟨measureReal_nonneg,measureReal_le_one⟩

theorem run_range (ν:ProbabilityMeasure ℝ) (x:Rows n p) (ap:0<a) (au:a<1):
    0≤runQuantile ν x a ∧ runQuantile ν x a≤1:=by
  let Q:=Measure.pi (fun _:Fin n=>(ν:Measure ℝ))
  let S:={t|a≤Q.real {w|rawRank (weighted x w)≤t}}
  have mem:(1:ℝ)∈S:=by
    have e:{w|rawRank (weighted x w)≤1}=univ:=Set.eq_univ_of_forall (fun w=>(raw_range _).2)
    change a≤Q.real _
    rw [e,measureReal_univ_eq_one];exact au.le
  have lower:∀t∈S,(0:ℝ)≤t:=by
    intro t ht
    by_contra! lt
    have e:{w|rawRank (weighted x w)≤t}=∅:=by
      ext w
      exact ⟨fun h=>False.elim (not_le.mpr lt ((raw_range _).1.trans h)),fun h=>False.elim h⟩
    change a≤Q.real _ at ht
    rw [e,measureReal_empty] at ht
    exact not_le.mpr ap ht
  exact ⟨le_csInf ⟨_,mem⟩ lower,csInf_le ⟨_,lower⟩ mem⟩

def displacement (a:ℝ) (x:Rows n p):ℝ:=
  a-(8*runQuantile runOneLaw x a-5*runQuantile runTwoLaw x a)/3

theorem disp_le (ap:0<a) (au:a<1) (x:Rows n p):|displacement a x|≤4:=by
  unfold displacement
  have h:=run_range runOneLaw x ap au
  have g:=run_range runTwoLaw x ap au
  rw [abs_le];constructor <;> linarith

theorem disp_meas (ap:0<a) (au:a<1):Measurable (displacement (n:=n) (p:=p) a):=by
  have h:=fun ν=>run_quantile_measurable (n:=n) (p:=p) ν (fun _=>a)
    measurable_const (fun _=>⟨ap,au⟩)
  exact measurable_const.sub (((measurable_const.mul (h runOneLaw)).sub
    (measurable_const.mul (h runTwoLaw))).div_const _)

theorem disp_int (P:RowLaw p) (ap:0<a) (au:a<1) (n:ℕ):
    Integrable (displacement a) (sample P n) ∧
    Integrable (fun x=>displacement a x^2) (sample P n):=by
  have h:Measurable (displacement (n:=n) (p:=p) a):=disp_meas ap au
  refine ⟨(integrable_const (4:ℝ)).mono' h.aestronglyMeasurable ?_,
    (integrable_const (16:ℝ)).mono' (h.pow_const 2).aestronglyMeasurable ?_⟩
  · exact ae_of_all _ fun x=>by rw [Real.norm_eq_abs];exact disp_le ap au x
  · filter_upwards with x
    rw [Real.norm_eq_abs,←sq_abs,abs_of_nonneg (sq_nonneg _)]
    nlinarith [disp_le ap au x,abs_nonneg (displacement a x)]

theorem exceptional_integral {X:Type*} [MeasurableSpace X] {Q:Measure X} [IsProbabilityMeasure Q]
    {f W:X→ℝ} {S:Set X} {A B L E:ℝ}
    (hi:Integrable f Q) (wi:Integrable W Q) (wn:∀x,0≤W x)
    (an:0≤A) (bn:0≤B) (bd:∀x,f x≤B) (loc:∀x∉S,f x≤A*W x)
    (bad:Q.real S≤L) (e:(∫x,W x ∂Q)≤E):
    (∫x,f x ∂Q)≤A*E+B*L:=by
  let T:=toMeasurable Q S
  have mt:MeasurableSet T:=measurableSet_toMeasurable _ _
  have id:Q.real T=Q.real S:=by unfold T Measure.real;rw [measure_toMeasurable]
  have i:=(wi.const_mul A)
  have j:=(integrable_const (μ:=Q) B).indicator mt
  have l:(∫x,f x ∂Q)≤∫x,A*W x+T.indicator (fun _=>B) x ∂Q:=by
    apply integral_mono hi (i.add j)
    intro x
    rw [Pi.add_apply]
    by_cases g:x∈T
    · rw [indicator_of_mem g]
      exact (bd x).trans (le_add_of_nonneg_left (mul_nonneg an (wn x)))
    rw [indicator_of_not_mem g,add_zero]
    exact loc x (fun h=>g (subset_toMeasurable Q S h))
  rw [integral_add i j,integral_const_mul,integral_indicator mt,setIntegral_const,smul_eq_mul,
    id,mul_comm _ B] at l
  exact l.trans (add_le_add (mul_le_mul_of_nonneg_left e an) (mul_le_mul_of_nonneg_left bad bn))

#print axioms exceptional_integral
end Pop

end SelfNormalized.TwoRunBounds
end
