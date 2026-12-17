import SelfNormalized.Section837Leg
import SelfNormalized.Section837Mean
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitStd fitFactor fitDual)
open EvenFit.One (fullCDF gramResponse)
open EvenFit.One.Trilinear (cubicResponse centeredCDF)
open EvenFit.One.Refit
open WildOrthantGeometry (orthant)
variable {s β : ℝ}
open EvenFit (Table outer affinePartial affineLayer)
open EvenFit.One.Trilinear (Cubic cubicLayer tensor monomial)
open scoped BigOperators
open EvenFit.One (fullTerm)
open EvenFit.One.Trilinear (weightedLayer weightedBase weightedMoment base_rows)
open EvenFit (gramDiff pop)
open WildCountSupport.PopulationAssembly (standardArray)

theorem lin_design (i : Fin n) :
    w.lin (centeredDesign id x i) = (w.lin (x i)-w.lin (vectorMean x))/√(n:ℝ) := by
  simp only [Weights.lin,scalar,applySum,centeredDesign,id_eq,vectorMean,empirical,
    ← sum_sub_distrib,sum_div]
  apply sum_congr rfl
  intro j _
  ring

theorem shifted_cube (i : Fin n) :
    (w.forms.translate (vectorMean x)).cube (x i) = w.forms.cube (centered x i) := rfl

theorem fitted_row (hl : 0 < l) (size : mass (linearArray n P F s β) ≤ √l)
    (x : Rows n p) (ν : ProbabilityMeasure ℝ) (i : Fin n) :
    let W := fittedWeights n P F s β l hl size
    let d := √(l/(n:ℝ))
    gramResponse n P F s (outer (x i))/n + cubicResponse P F x s i +
      linearResponse n P F s (centeredDesign id x i)*rowPay P F x s β ν i =
    (responseScale n P F s l*l) * (W.forms.fitted W.lin (fourth ν) d (vectorMean x) (x i)/n) := by
  intro W d
  have a := fitted_response hl size x 1 i
  simp only [one_mul,markQuad,markCube] at a
  have e : β*linearResponse n P F s (centeredDesign id x i) =
      d*(W.lin (x i)-W.lin (vectorMean x)) := by
    rw [fitted_linear hl size,lin_design]
    unfold d W
    rw [Real.sqrt_div hl.le]
    ring
  rw [rowPay,← mul_assoc,mul_comm _ β,e,Forms.fitted,poly,shifted_cube,a.1,a.2]
  unfold W d
  ring

theorem correction_identity (hl : 0 < l) (size : mass (linearArray n P F s β) ≤ √l)
    (x : Rows n p) (ν : ProbabilityMeasure ℝ) :
    let W := fittedWeights n P F s β l hl size
    let d := √(l/(n:ℝ))
    gCorrection P F x s + tCorrection P F x s β ν =
    (responseScale n P F s l*l) *
      empirical (W.forms.fitted W.lin (fourth ν) d (vectorMean x)) x -
        gramResponse n P F s (pop id P) := by
  intro W d
  have e := congrArg (fun f : Fin n → ℝ => ∑ i,f i) (funext fun i => fitted_row hl size x ν i)
  simp only [sum_add_distrib,← mul_sum,← Finset.sum_div] at e
  unfold gCorrection gramCorrection tCorrection empirical
  rw [sub_add_eq_add_sub,sub_add_eq_add_sub]
  exact congrArg (fun z => z-gramResponse n P F s (pop id P)) e
#print axioms correction_identity
end OrdinaryWildThreeHalves.Calibration.Endpoints
