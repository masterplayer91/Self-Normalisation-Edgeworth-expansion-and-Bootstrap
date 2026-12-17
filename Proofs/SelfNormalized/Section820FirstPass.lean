import SelfNormalized.Section820RefitLaw
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

theorem lift_charge {Ω Ξ:Type} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ:Measure Ω} [IsProbabilityMeasure μ] (ξ:Measure Ξ) [IsProbabilityMeasure ξ]
    {f:Ω→ℝ} {r:ℝ} (h:Charge μ f r):Charge (μ.prod ξ) (fun z=>f z.1) r:=by
  have m:Measurable (fun z:Ω×Ξ=>f z.1):=h.meas.comp measurable_fst
  refine ⟨m,fun _=>h.nn _,?_,?_⟩
  · rw [integrable_prod_iff m.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun x=>integrable_const (f x),by simpa using h.int.norm⟩
  · rw [integral_fun_fst,measureReal_univ_eq_one,one_smul];exact h.est

/-- A single deterministic enlargement suffices for any prescribed
moderate-deviation band. -/
def passCap (κ L:ℝ):=√(1+L^2+2*(1/κ/κ*L^2+1))

theorem pass_bounds (kp:0<κ) (d₁:1≤D) (tu:|t|≤L*√D):
    1≤passCap κ L*√D ∧ |t|≤passCap κ L*√D ∧
    2*(1/κ/κ*t^2+1) ≤ (passCap κ L*√D)^2:=by
  have dp:=zero_lt_one.trans_le d₁
  have a:0≤1/κ/κ:=by positivity
  have d:0≤passCap κ L*√D:=by unfold passCap;positivity
  have e:(passCap κ L*√D)^2=(1+L^2+2*(1/κ/κ*L^2+1))*D:=by
    unfold passCap
    rw [mul_pow,sq_sqrt dp.le,sq_sqrt (by positivity)]
  have h:t^2≤L^2*D:=by
    simpa only [sq_abs,mul_pow,sq_sqrt dp.le] using pow_le_pow_left₀ (abs_nonneg t) tu 2
  have w:=mul_nonneg (sq_nonneg L) dp.le
  have v:=mul_nonneg a w
  constructor
  · nlinarith only [d,e,w,v,d₁]
  constructor
  · nlinarith only [d,e,w,v,d₁,h,sq_abs t]
  · rw [e];linarith only [mul_le_mul_of_nonneg_left h a,w,d₁]

theorem fitted_projected {M₆ b:ℝ} (wt:weightClass ν B) (match3:Matches ν)
    (kp:0<κ) (up:0<U) (cp:0<c) (gap:ScalarGap ν c) (ep:0<η) (eu:η<1/2)
    (mn:0≤M) (an:0≤M₆) (bp:0<b) (bu:b≤1/2) (L:ℝ):
    ∃C:ℝ,0<C ∧ ∀(n p:ℕ)[NeZero n][NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    Section811.dataClass6 P M κ U M₆ →
    (∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃V:Rows n p→ℝ, Charge (sample P n) V (C*(logSize n p^3/n)) ∧
    ∀x,∀t:ℝ,0<t → s≤t → |t|≤L*√(logSize n p) →
        |leftFit ν x t-clippedFormula P A b x t| ≤ V x:=by
  obtain ⟨C,hc,law⟩:=fitted_law wt match3 kp up cp gap ep eu mn an bp bu
    (show 0≤passCap κ L from sqrt_nonneg _)
  refine ⟨2*C,by positivity,?_⟩
  intro n p _ _ P A data fac s sn cent
  obtain ⟨E,W,bad,cw,h⟩:=law n p P A data fac s sn cent
  obtain ⟨V,cv,dom,ex⟩:=charge_bad bad cw
  rw [mul_assoc]
  refine ⟨V,cv,?_⟩
  intro x t tp st tu
  have d:=clamp_distance (y:=affineCDF P A b x t)
    (show leftFit ν x t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)
  by_cases v:x∈E
  · exact d.trans ((min_le_left ..).trans (ex x v))
  obtain ⟨j,k,l⟩:=pass_bounds kp (logSize_ge_one n p) tu
  exact d.trans ((min_le_right ..).trans ((h x v t tp st j k l).trans (dom _)))

end OrdinaryWildThreeHalves.EvenFit.One
