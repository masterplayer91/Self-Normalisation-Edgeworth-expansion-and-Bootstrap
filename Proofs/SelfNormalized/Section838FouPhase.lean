import SelfNormalized.Section838FouModel
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace SelfNormalized.Cramer
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The characteristic transform of an arbitrary measurable real row phase.
For a vector row the phase is the inner product with its frequency. -/
noncomputable def phi (μ : Measure Ω) (f : Ω → ℝ) : ℂ :=
  ∫ x, Complex.exp ((f x : ℂ)*Complex.I) ∂μ

end SelfNormalized.Cramer
namespace SelfNormalized.WildFitted
def cubicPhase (a b c x : ℝ) : ℝ := a*x+b*x^2+c*x^3
end SelfNormalized.WildFitted
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
set_option maxHeartbeats 3200000
open SelfNormalized.WildFitted (cubicPhase)
open SelfNormalized.Cramer (phi)
def Gap3 (ν:ProbabilityMeasure ℝ) (d:ℝ) :=
  ∀u v w:ℝ,d*min 1 (u^2)≤1-‖phi (ν:Measure ℝ) (cubicPhase u v w)‖

open Trilinear (cubicResponse centeredCDF)
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

def qRow (j:Fin k) (i:Fin n):ℝ:=
  α*(gramResponse n P F r (outer (x i))/n) - t/2*((x i (J j)-(∑h,x h (J j))/n)^2/n)
def cRow (i:Fin n):ℝ:=α*cubicResponse P F x r i
def shift:ℝ:=t/2 - ∑ i,α*(gramResponse n P F r (outer (x i))/n+cubicResponse P F x r i)

/-- Exact scalar phase of the fitted statistic including the centered refit. -/
theorem fitted_phase (w:Vec n) (j:Fin k) :
    refitTrial P F J x t r α w j=shift P F x t r α+
    ∑i,cubicPhase (centeredDesign J x i j) (qRow P F J x t r α j i) (cRow P F x r α i) (w i):=by
  have e:=Band.proxy_rows P F x w r
  rw [←neg_sub] at e
  have h:=neg_inj.mp e
  simp only [refitTrial,h,fitTrial,coordinateEmpiricalSquare,resample,one_mul,shift,
    Finset.sum_div,Finset.mul_sum]
  rw [add_assoc,sub_add_eq_add_sub (t/2),add_sub_assoc]
  congr 1
  simp only [←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  unfold cubicPhase qRow cRow centeredDesign
  simp only [Finset.sum_div,Finset.mul_sum]
  ring

theorem continuous_trial:Continuous (refitTrial P F J x t r α):=by
  apply continuous_pi
  intro j
  simp only [fitted_phase,cubicPhase]
  fun_prop
end OrdinaryWildThreeHalves.EvenFit.One.Refit
