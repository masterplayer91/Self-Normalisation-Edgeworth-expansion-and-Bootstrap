import SelfNormalized.Section838Root
import SelfNormalized.Section838Inverse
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
def Secant (U η c:ℝ) := ∀(p:ℕ)[NeZero p] (P:ProbabilityMeasure (Vec p))
    (F:Matrix (Fin p) (Fin p) ℝ) {M κ s d:ℝ}, dataClass P M κ U →
    (∀i j,(∑l,F i l*F j l)=correl P i j) →
    η ≤ gaussianMaxCDF F s → gaussianMaxCDF F s ≤ 1-η →
    0<d → √(logSize 1 p)*d ≤ c*(η/2) →
    √(logSize 1 p)/c ≤ (gaussianMaxCDF F (s+d)-gaussianMaxCDF F s)/d

theorem lower_secant (up:0<U) (ep:0<η) (eu:η<1/2) :
    ∃c:ℝ,0<c ∧ Secant U η c:=by
  obtain ⟨c,cp,iv⟩:=WildWinnerShift.gaussian_inverse_central up (half_pos ep) (by linarith)
  refine ⟨c,cp,?_⟩
  intro p _ P F M κ s d law fac low high dp u
  rw [div_le_div_iff₀ cp dp,mul_comm _ c]
  rcases le_total (gaussianMaxCDF F (s+d)) (1-η/2) with e|e
  · have b:=iv p P F law fac (show s≤s+d by linarith) (by linarith only [low,ep]) e
    simpa [logSize] using b
  · exact u.trans (mul_le_mul_of_nonneg_left (by linarith only [high,e]) cp.le)

variable [NeZero p] {d:ℝ}
theorem pivot_eq (h:Central P F M κ U η q s) (cp:0<c)
    (sec:Secant U η c) (dp:0<d) (small:√(logSize 1 p)*d ≤ c*(η/2)):
    pivot F c d s=(gaussianMaxCDF F (s+d)-gaussianMaxCDF F s)/d ∧
    0<pivot F c d s ∧ √(logSize 1 p)/c ≤ pivot F c d s:=by
  exact ⟨max_eq_right (sec p P F h.law h.fac h.lower h.upper dp small),
    pivot_pos F cp _ _,pivot_low ..⟩

theorem calibrated_secant (law:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (fac:∀i j,(∑l,F i l*F j l)=correl P i j)
    (mn:0≤M) (ep:0<η) (eu:η<1/2) (cp:0<c) (sec:Secant U η c)
    (dp:0<d) (step:√(logSize 1 p)*d ≤ c*(η/2))
    (al:2*η≤a) (au:a≤1-2*η) (n:ℕ)
    (small:rootCost M κ U η c * ((√(logSize 1 p))^3/√(n:ℝ))≤η):
    ∃ s f, Central P F M κ U η (height η p) s ∧
      f=(gaussianMaxCDF F (s+d)-gaussianMaxCDF F s)/d ∧
      0<f ∧ √(logSize 1 p)/c ≤ f ∧ calibrationLevel n P F s f⁻¹=a:=by
  obtain ⟨s,h,hit⟩:=root law kp up fac mn ep eu cp d al au n small
  obtain ⟨eq,fp,le⟩:=pivot_eq h cp sec dp step
  exact ⟨s,_,h,eq,fp,le,hit⟩
#print axioms calibrated_secant
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
