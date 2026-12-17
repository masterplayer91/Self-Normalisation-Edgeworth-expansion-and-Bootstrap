import SelfNormalized.Section837Second
import SelfNormalized.Section837Third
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

theorem correction_marks (hm : ResponseMatch w P F x x s l α 1) :
    gCorrection P F x s =
    α*(∑ i,(markQuad w l x i+markCube w l x i)) - gramResponse n P F s (pop id P) := by
  have r (i) := hm i
  simp only [one_mul] at r
  simp only [gCorrection,gramCorrection,sum_div,sub_add_eq_add_sub,←sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [(r i).1,(r i).2,mul_add]

theorem recenter_identity (h : ResponseMatch w P F x x s l α 1)
    (v : Fin n → ℝ) (hy : ResponseMatch w P F (draw x v) (draw x v) s l α 1) :
    gCorrection P F (draw x v) s - gCorrection P F x s -
      (centeredCDF P F x v s-fullCDF P F x s) =
      α*(quadraticError w l x v+cubicError w l x v) := by
  have f := displacement_eq w h v
  rw [one_mul] at f
  rw [correction_marks w hy,correction_marks w h,f,sub_sub_sub_cancel_right]
  simp only [quadraticError,cubicError,impulse,markTerm,←sum_add_distrib,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  ring
#print axioms recenter_identity
end OrdinaryWildThreeHalves.Calibration.Endpoints
