import SelfNormalized.Section838Derivative
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
variable [NeZero p]
open WildCountSupport.PopulationAssembly (standardArray)
theorem Central.density_hi (h:Central P F M κ U η (height η p) s):
    diff P F s≤(1+jointBudget κ U η 0)*√(logSize 1 p):=by
  let l:=√(logSize 1 p)
  letI:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  have lp:0<l:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one _ _))
  have lo:0≤gaussianMaxCDF F s:=h.ep.le.trans h.lower
  have hi:gaussianMaxCDF F (s+1/l)≤1:=measureReal_le_one
  have e: s-(s+1/l)≤0/√(logSize 1 p):=by rw [zero_div];linarith only [one_div_nonneg.mpr lp.le]
  have t:= (abs_le.mp (h.taylor le_rfl e)).1
  rw [add_sub_cancel_left,show √(logSize 1 p)*(1/l)=1 by change l*(1/l)=1;field_simp,
      one_pow,mul_one,mul_one_div] at t
  exact (div_le_iff₀ lp).mp (by linarith only [t,lo,hi])

variable (law:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (fac:∀i j,(∑l,F i l*F j l)=correl P i j)
include law kp up fac
theorem calibrated_derivative (mn:0≤M) (ep:0<η) (eu:η<1/2) (cp:0<c) (sec:Secant U η c)
    (al:2*η≤a) (au:a≤1-2*η) (n:ℕ)
    (small:rootCost M κ U η c * ((√(logSize 1 p))^3/√(n:ℝ))≤η):
    ∃ s, Central P F M κ U η (height η p) s ∧
      HasDerivAt (gaussianMaxCDF F) (diff P F s) s ∧
      √(logSize 1 p)/c ≤ diff P F s ∧
      calibrationLevel n P F s (diff P F s)⁻¹=a:=by
  let f:=fun s=>max (√(logSize 1 p)/c) (diff P F s)
  have fc:Continuous f:=continuous_const.max (diff_cont law fac)
  have fl (s):√(logSize 1 p)/c≤f s:=le_max_left _ _
  have fp (s):0<f s:=(div_pos (sqrt_pos.mpr (zero_lt_one.trans_le
    (logSize_ge_one 1 p))) cp).trans_le (fl s)
  have hy:η<1:=by linarith
  obtain ⟨x,hx⟩:=has_cut law fac ep hy
  obtain ⟨y,hy'⟩:=has_cut law fac (sub_pos.mpr hy) (sub_lt_self _ ep)
  have mon:=maxcdf_monotone F
  have xy:x≤y:=by
    by_contra! h
    linarith only [mon h.le,hx,hy',eu]
  have cx:=central law kp up fac ep hy hx.ge (by linarith only [hx,eu])
  have cy:=central law kp up fac ep hy (by rw [hy'];linarith) hy'.le
  have lx:=(abs_le.mp ((cx.level_rate cp (fl x) mn n).trans small)).2
  have ly:=(abs_le.mp ((cy.level_rate cp (fl y) mn n).trans small)).1
  have ct:=calibration_cont law fac n (fc.inv₀ (fun s=>(fp s).ne'))
  obtain ⟨s,⟨lo,hi⟩,hit⟩:=intermediate_value_Icc xy ct.continuousOn
    (show a∈Set.Icc _ _ from ⟨by linarith only [hx,lx,al],
      by linarith only [hy',ly,au]⟩)
  have cen:=central law kp up fac ep hy (hx.ge.trans (mon lo)) ((mon hi).trans hy'.le)
  have b:=cen.slope_low cp sec
  change calibrationLevel n P F s (f s)⁻¹=a at hit
  have e:f s=diff P F s:=max_eq_right b
  rw [e] at hit
  exact ⟨s,cen,cen.derivative,b,hit⟩

#print axioms calibrated_derivative
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
