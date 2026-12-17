import SelfNormalized.Section827PopResult
import SelfNormalized.Section827MixExact
import SelfNormalized.Section827MixDamp
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}


variable [NeZero p] [NeZero n] {V η:ℝ} {w:NumSpace p→ℂ}
    {χ:ScatterSpace p→ℝ} {x:Rows n p} {g:RankPlane p→ℂ}
theorem recovered_meas (P:RowLaw p) (n:ℕ):Measurable (recovered P n):=by
  have fm:Measurable (mixture P n):=by
    have m:Measurable (fun y:RankPlane p×(Fin p→ℝ)=>mixArm (lin n y.1 y.2) (quad n y.1 y.2)):=by
      unfold mixArm rowNormal lin quad rawFeature;fun_prop
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  have cm:Measurable (mixCubic P n):=by
    have m:Measurable (fun y:RankPlane p×(Fin p→ℝ)=>
        oddSymbol (lin n y.1 y.2) (quad n y.1 y.2)*mixArm (lin n y.1 y.2) (quad n y.1 y.2)):=by
      unfold oddSymbol mixArm rowNormal lin quad rawFeature;fun_prop
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  have qm:Measurable (mixQuartic P n):=by
    have m:Measurable (fun y:RankPlane p×(Fin p→ℝ)=>
        evenSymbol 1 (lin n y.1 y.2) (quad n y.1 y.2)*mixArm (lin n y.1 y.2) (quad n y.1 y.2)):=by
      unfold evenSymbol mixArm rowNormal lin quad rawFeature;fun_prop
    exact m.stronglyMeasurable.integral_prod_right'.measurable
  unfold recovered;fun_prop

theorem tilt_weight (ap:0<a) (ac:a≤c) (wt:spectralWeight volume a m n U g):
    spectralWeight volume c m n U g:=by
  obtain ⟨gm,gi,gb,gs⟩:=wt
  refine ⟨gm,gi,gb,?_⟩
  let h:=fun b:ℝ=>fun z=>‖g z‖*freqAmp z^12*exp (-b*firstEnergy z)
  have int (b:ℝ) (bn:0≤b):Integrable (h b):=by
    have q:Measurable (fun z:RankPlane p=>exp (-b*firstEnergy z)):=by
      unfold firstEnergy;fun_prop
    refine gi.mono' (gi.aestronglyMeasurable.mul q.aestronglyMeasurable) ?_
    filter_upwards with z
    unfold h
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by unfold firstEnergy;positivity)))
  refine (integral_mono (int c (ap.le.trans ac)) (int a ap.le) ?_).trans gs
  intro z
  exact mul_le_mul_of_nonneg_left
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg ac)
      (by unfold firstEnergy;positivity))) (by positivity)

theorem lift_lip (ap:0<a) (ad:a≤c) (lip:JetLip w χ η a V x):JetLip w χ η c V x:=
  ⟨fun v hv=>tilt_weight ap ad (lip.1 v hv),
   fun v hv u hu=>tilt_weight ap ad (lip.2 v hv u hu)⟩

def matchedValue (P:RowLaw p) (w:NumSpace p→ℂ) (χ:ScatterSpace p→ℝ)
    (x:Rows n p) (t:ℝ):ℝ:=
    (∫z,translate (center x) (jetBand w χ x (t,0)) z*
      (∫y,scatterPhase z y*evenPolynomial 1 y z ∂sample P n)).re

theorem integral_compare (std:standardRows P) (hm:momentBound P 6 M)
    (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (ap:0<a) (ad:a≤damping b ρ) (un:0≤U) (wt:spectralWeight volume a m n U g)
    (sym:∀z,g (flipNum z)=g z) {J:ℝ} (jn:0≤J)
    (eb:∀z,‖(actual P n z^n+actual P n (flipNum z)^n)/2-recovered P n z‖≤
      J/(n:ℝ)^2*freqAmp z^12*exp (-a*min (n:ℝ) (firstEnergy z))):
    ‖(∫z,g z*approx P n z)-(∫z,g z*(∫y,scatterPhase z y*evenPolynomial 1 y z ∂sample P n))‖≤
      (bill P a+J)*(U*(expCost a m+1))/(n:ℝ)^2:=by
  have am:=actual_meas P n
  have ia:Integrable (fun z=>g z*actual P n z^n):=by
    refine (weight_int wt).norm.mono' (wt.1.mul (am.pow_const n)).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (phi_bound ..))
  obtain ⟨ie,ea⟩:=integrated std (third_of_six P M hm) gap bp ru ap ad un wt
  let v:=fun z=>(actual P n z^n+actual P n (flipNum z)^n)/2
  have vm:Measurable v:=by
    have r:Measurable (flipNum (p:=p)):=(flipNum_embedding p).measurable
    unfold v;fun_prop
  obtain ⟨im,em⟩:=comb_integral ap un (div_nonneg jn (sq_nonneg _)) wt
      (vm.sub (recovered_meas P n)) eb
  obtain ⟨iv,eq⟩:=mul_even (f:=fun z=>actual P n z^n) sym ia
  have e₁:(fun z=>g z*approx P n z)=fun z=>g z*actual P n z^n-g z*error P n z:=by
    funext z;unfold error;ring
  have e₂:(fun z=>g z*(∫y,scatterPhase z y*evenPolynomial 1 y z ∂sample P n))=
      fun z=>g z*v z-g z*(v z-recovered P n z):=by
    funext z;rw [(fitted_polynomial_mean hm n z).2];ring
  rw [e₁,e₂,integral_sub ia ie,integral_sub iv im,eq]
  change ‖((∫z,g z*v z)-_)-((∫z,g z*v z)-_)‖≤_
  rw [sub_sub_sub_cancel_left]
  refine (norm_sub_le ..).trans ((add_le_add
    ((norm_integral_le_integral_norm ..).trans em)
    ((norm_integral_le_integral_norm ..).trans ea)).trans_eq ?_)
  ring

#print axioms integral_compare

end SelfNormalized.TwoRunBounds.Pop
end
