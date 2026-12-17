import SelfNormalized.Section818ShortTies
open Real MeasureTheory Set Filter
open scoped ENNReal Topology BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge.Rank
open DoubleWild
set_option maxHeartbeats 1500000
variable {Ω T : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ξ : Measure T) [IsProbabilityMeasure ξ]
    (f : Ω → ℝ) (G : Ω → T → ℝ) {a r L t d : ℝ}

/-- A deterministic cutoff can be used for this test. The fractional
weight may depend on the parent observation. -/
def atCut (E:Set Ω) (w:Ω→ℝ) (a r L t:ℝ) :=
  (∫ x in E,w x * cutShort μ ξ f G (a+t) x ^ 2 ∂μ) ≤ L*r^2*t

theorem price_weight (fm:Measurable f) (gm:Measurable (Function.uncurry G))
    (high:∀x,f x≤1) (tp:0<t) (tu:a+t≤1)
    {w:Ω→ℝ} (wi:Integrable w μ) (wn:∀x,0≤w x)
    (supp:∀x,w x≠0→ rankCut μ f (a+t)≤f x)
    {S E:Set Ω} (sm:MeasurableSet S) (se:S⊆E)
    (pass:∀x∈S,a+t≤position μ f x → strict ξ f G x≤a)
    (bound:atCut μ ξ f G E w a r L t):
    (∫x in S,w x ∂μ) ≤ L*r^2/t :=by
  let D:=cutShort μ ξ f G (a+t)
  let q:=rankCut μ f (a+t)
  have dm:Measurable D:=by
    have m:Measurable (fun x=>ξ.real {v|G x v<q}):=
      (measurable_measure_prodMk_left (ν:=ξ)
       (measurableSet_lt gm (measurable_const (a:=q)))).ennreal_toReal
    exact measurable_const.max (measurable_const.sub m)
  have di:Integrable (fun x=>w x*D x^2) μ:=by
    refine wi.mono' (wi.aestronglyMeasurable.mul (dm.pow_const 2).aestronglyMeasurable) ?_
    filter_upwards with x
    have h:0≤D x:=le_max_left ..
    have u:D x≤1:=max_le zero_le_one ((sub_le_self _ measureReal_nonneg).trans tu)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (wn x) (sq_nonneg _))]
    exact mul_le_of_le_one_right (wn x) (pow_le_one₀ h u)
  have p:(∫x in S,w x ∂μ)*t^2 ≤ L*r^2*t:=by
    rw [←integral_mul_const]
    refine le_trans ?_ ((setIntegral_mono_set di.integrableOn
      (ae_of_all _ fun x=>mul_nonneg (wn x) (sq_nonneg (D x))) (ae_of_all _ (fun _ h=>se h))).trans bound)
    apply setIntegral_mono_on (wi.mul_const _).integrableOn di.integrableOn sm
    intro x hx
    by_cases z:w x=0
    · simp [z]
    have qx:=supp x z
    have m:a+t≤position μ f x:=(rankCut_hit μ f fm high tu).trans
      (measureReal_mono (fun y hy=>le_trans hy qx))
    have s:ξ.real {v|G x v<q}≤a:=(measureReal_mono (s₂:={v|G x v<f x})
        (fun v hv=>lt_of_lt_of_le hv qx)).trans (pass x hx m)
    have e:t≤D x:=(show t≤a+t-ξ.real {v|G x v<q} by linarith).trans (le_max_right ..)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ tp.le e _) (wn x)
  rw [le_div_iff₀ tp]
  apply le_of_mul_le_mul_right _ tp
  rw [mul_assoc,←sq]
  exact p

end OrdinaryWildThreeHalves.Section811.Bridge.Rank
