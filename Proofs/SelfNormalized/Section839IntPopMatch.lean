import SelfNormalized.Section839IntActual
import SelfNormalized.Section838Coverage
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open EvenFit (outer)
open EvenFit.One (gramResponse)
open OrdinaryWildThreeHalves.AdaptiveSieve
set_option maxHeartbeats 3200000
variable {n p : ℕ} {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ K l g s β f η c τ B a : ℝ}

/-- The unsmoothed one-sided correction of the *moved* statistic.
The second term retains the covariance of the centered row score with the
linear response. This generally differs from the correction for the
ordinary maximum without a shift. -/
def movedShift (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s g:ℝ) (Y:Vec p→ℝ) (v:Vec p) :=
  rowFunction n P F s v + (g*linearResponse n P F s v)*Y v

def movedLevel (n:ℕ) (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (s g:ℝ) (Y:Vec p→ℝ) :=
  gaussianMaxCDF F s + (∫ v,movedShift n P F s g Y v ∂(P:Measure (Vec p)))/√n

/-- Algebraic identity, valid for an arbitrary scalar row function. -/
theorem movedShift_match (hl:0<l) (size:mass (linearArray n P F s f⁻¹) ≤ √l)
    (Y:Vec p→ℝ) (v:Vec p) :
    let W:=fittedWeights n P F s f⁻¹ l hl size
    let A:=responseScale n P F s l
    movedShift n P F s (A*l/f) Y v =
      popShift n P F s f⁻¹ v + A*l*√l*(W.lin v * (Y v-W.forms.quad v)) := by
  intro W A
  have lin : f⁻¹*linearResponse n P F s v = √l*W.lin v := fitted_linear hl size v
  have gram : gramResponse n P F s (outer v)=A*(l*W.forms.quad v) :=
    response_quad n P F s l hl v
  unfold movedShift popShift
  rw [show A*l/f*linearResponse n P F s v = A*l*(f⁻¹*linearResponse n P F s v) by ring,
    lin,gram]
  ring

/-- The compensating covariance has size O(l²/n), with fourth moments
alone on the original row. Both integrals are genuine Bochner integrals. -/
theorem movedShift_integral (law:dataClass P M κ K) (mn:0≤M)
    (hl:0<l) (size:mass (linearArray n P F s f⁻¹) ≤ √l) (τ d:ℝ) :
    let W:=fittedWeights n P F s f⁻¹ l hl size
    let A:=responseScale n P F s l
    let Y:=Strip.rowScore P W τ d
    let μ:Measure (Vec p):=P
    Integrable (movedShift n P F s (A*l/f) Y) μ ∧
      |(∫ v,movedShift n P F s (A*l/f) Y v ∂μ) - (∫ v,popShift n P F s f⁻¹ v ∂μ)| ≤
        A*l*√l * (factor τ * (|d| * (6*M+M+M))) := by
  intro W A Y μ
  have mom:Moments μ M:=
    ⟨fun j => (law.1 j).1,fun j => (law.1 j).2.2.1,fun j => (law.1 j).2.2.2⟩
  obtain ⟨pr,li,lz⟩:=W.projection mom mn
  let h:=fun v=>W.lin v*(Y v-W.forms.quad v)
  have hh:Integrable h μ ∧ |∫ v,h v ∂μ|≤factor τ*(|d| *(6*M+M+M)):=
    (W.forms.model (W.marginal mom) mn).aug_covariance pr τ d W.lin pr.meas li lz pr.int pr.bound
  have pi:Integrable (popShift n P F s f⁻¹) μ:=cubic_integrable law popShift_cubic
  have ap:0<A:=responseScale_pos ..
  have eq (v:Vec p) : movedShift n P F s (A*l/f) Y v =
      popShift n P F s f⁻¹ v + A*l*√l*h v := movedShift_match hl size Y v
  rw [funext eq]
  refine ⟨pi.add (hh.1.const_mul _),?_⟩
  rw [integral_add pi (hh.1.const_mul _),integral_const_mul,add_sub_cancel_left,abs_mul,
      abs_of_pos (by positivity : 0 < A*l*√l)]
  exact mul_le_mul_of_nonneg_left hh.2 (by positivity)

#print axioms movedShift_integral
end OrdinaryWildThreeHalves.Calibration.Endpoints
