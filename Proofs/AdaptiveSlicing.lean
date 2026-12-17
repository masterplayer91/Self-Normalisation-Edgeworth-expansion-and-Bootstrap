import AdaptiveCrossing
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section
namespace SelfNormalized.AdaptiveMarks
set_option maxHeartbeats 500000
/-- Conditional integration for a mark-dependent two-sided narrow interval, including
its inverse likelihood, on two independent blocks. The opposite block need only
satisfy the displayed window concentration for deterministic centers and widths. -/
theorem conditional_strip {X Y:Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ:Measure X) (ν:Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (S V:X→ℝ) (T:Y→ℝ) (sm:Measurable S) (vm:Measurable V) (tm:Measurable T)
    {a x scale C ε:ℝ} (an:0≤a) (xn:0≤x) (cn:0≤C) (en:0≤ε) (budget:a*x≤scale)
    (window:∀u d:ℝ,0≤d → ν.real {z|u≤T z ∧ T z≤u+d}≤C*(d+ε)):
    let R := (μ.prod ν).withDensity (fun z=>ENNReal.ofReal (exp (-(a*(S z.1+T z.2-x)))))
    R {z|strip x (V z.1) (S z.1+T z.2)} ≤
      ∫⁻ z,ENNReal.ofReal (exp (scale*|V z|)*(C*(2*x*(V z)^2+ε))) ∂μ :=by
  intro R
  let B: Set (X×Y):={z|strip x (V z.1) (S z.1+T z.2)}
  let W:=fun z:X×Y=>ENNReal.ofReal (exp (-(a*(S z.1+T z.2-x))))
  have bm:MeasurableSet B:=by
    dsimp only [B,strip]
    have sf:= (sm.comp (measurable_fst (β:=Y))).add (tm.comp measurable_snd)
    have g:Measurable (fun z:X×Y=>x-2*x*(V z.1)^2):=measurable_const.sub (measurable_const.mul ((vm.comp measurable_fst).pow_const 2))
    apply (measurableSet_le g sf).inter
    exact (measurableSet_le (measurable_const.sub (measurable_const.mul (vm.abs.comp measurable_fst)))
       ((sm.comp measurable_fst).add (tm.comp measurable_snd))).inter
       (measurableSet_le ((sm.comp measurable_fst).add (tm.comp measurable_snd)) measurable_const)
  have wm:Measurable W:=by dsimp [W];fun_prop
  change (μ.prod ν).withDensity W B≤_
  rw [withDensity_apply _ bm,←lintegral_indicator bm,lintegral_prod _ (wm.indicator bm).aemeasurable]
  apply lintegral_mono;intro u
  let d:=2*x*(V u)^2
  let h:=x-d-S u
  let A:Set Y:={z|h≤T z ∧ T z≤h+d}
  have dn:0≤d:=by dsimp [d];positivity
  have am:MeasurableSet A:=(measurableSet_le measurable_const tm).inter (measurableSet_le tm measurable_const)
  have dominate (y:Y):B.indicator W (u,y)≤A.indicator (fun _=>ENNReal.ofReal (exp (scale*|V u|))) y:=by
    by_cases yes:(u,y)∈B
    · obtain ⟨low,inv,upper⟩:=show strip x (V u) (S u+T y) from yes
      change x-2*x*(V u)^2≤S u+T y at low
      change x-x*|V u|≤S u+T y at inv
      change S u+T y≤x at upper
      have mem:y∈A:=by dsimp only [A,mem_setOf_eq,h,d];constructor <;> linarith
      rw [B.indicator_of_mem yes,A.indicator_of_mem mem]
      apply ENNReal.ofReal_le_ofReal;apply exp_le_exp.mpr
      have q:=mul_le_mul_of_nonneg_left inv an
      have v:=mul_le_mul_of_nonneg_right budget (abs_nonneg (V u))
      nlinarith only [q,v]
    · rw [B.indicator_of_not_mem yes];exact zero_le _
  have e:=lintegral_mono (μ:=ν) dominate
  apply e.trans
  rw [lintegral_indicator am,setLIntegral_const]
  have ww:=window h d dn
  have mass:ν A≤ENNReal.ofReal (C*(d+ε)):=by rw [←ENNReal.ofReal_toReal (measure_ne_top ν A)];exact ENNReal.ofReal_le_ofReal ww
  change ENNReal.ofReal (exp (scale*|V u|))*ν A≤ENNReal.ofReal (exp (scale*|V u|)*(C*(d+ε)))
  rw [ENNReal.ofReal_mul (exp_pos _).le];exact mul_le_mul_left' mass _
end SelfNormalized.AdaptiveMarks
end
