import SelfNormalized.Section838Size
import SelfNormalized.Section838Curve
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
def pivot (F:Matrix (Fin p) (Fin p) ℝ) (c d s:ℝ):=
  max (√(logSize 1 p)/c) ((gaussianMaxCDF F (s+d)-gaussianMaxCDF F s)/d)
theorem pivot_low (F:Matrix (Fin p) (Fin p) ℝ) (c d s:ℝ):
    √(logSize 1 p)/c ≤ pivot F c d s:=le_max_left _ _
theorem pivot_pos [NeZero p] (F:Matrix (Fin p) (Fin p) ℝ) (cp:0<c) (d s:ℝ):
    0 < pivot F c d s := (div_pos (sqrt_pos.mpr (zero_lt_one.trans_le
      (logSize_ge_one 1 p))) cp).trans_le (pivot_low ..)

variable [NeZero p] (law:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (fac:∀i j,(∑l,F i l*F j l)=correl P i j)
include law fac
theorem pivot_cont (c d:ℝ) : Continuous (pivot F c d):=by
  have h:=cdf_cont law fac
  exact continuous_const.max (((h.comp (continuous_id.add continuous_const)).sub h).div_const _)

include kp up
theorem root (mn:0≤M) (ep:0<η) (eu:η<1/2) (cp:0<c) (d:ℝ)
    (al:2*η≤a) (au:a≤1-2*η) (n:ℕ)
    (small:rootCost M κ U η c * ((√(logSize 1 p))^3/√(n:ℝ))≤η):
    ∃ s, Central P F M κ U η (height η p) s ∧
      calibrationLevel n P F s (pivot F c d s)⁻¹=a:=by
  have hy:η<1:=by linarith
  obtain ⟨x,hx⟩:=has_cut law fac ep hy
  obtain ⟨y,hy'⟩:=has_cut law fac (sub_pos.mpr hy) (sub_lt_self _ ep)
  have mon:=maxcdf_monotone F
  have xy:x≤y:=by
    by_contra! h
    linarith only [mon h.le,hx,hy',eu]
  have cx:=central law kp up fac ep hy hx.ge (by linarith only [hx,eu])
  have cy:=central law kp up fac ep hy (by rw [hy'];linarith) hy'.le
  have lx:=(abs_le.mp ((cx.level_rate cp (pivot_low F c d x) mn n).trans small)).2
  have ly:=(abs_le.mp ((cy.level_rate cp (pivot_low F c d y) mn n).trans small)).1
  have ct:=calibration_cont law fac n ((pivot_cont law fac c d).inv₀
    (fun s=>(pivot_pos F cp d s).ne'))
  obtain ⟨s,⟨lo,hi⟩,hit⟩:=intermediate_value_Icc xy ct.continuousOn
    (show a∈Set.Icc _ _ from ⟨by linarith only [hx,lx,al],
      by linarith only [hy',ly,au]⟩)
  exact ⟨s,central law kp up fac ep hy (hx.ge.trans (mon lo)) ((mon hi).trans hy'.le),hit⟩
#print axioms root
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
