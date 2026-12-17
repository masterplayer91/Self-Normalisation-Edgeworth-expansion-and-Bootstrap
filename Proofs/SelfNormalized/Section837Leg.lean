import SelfNormalized.Section837Summed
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
open EvenFit.One.Trilinear (unit)
theorem leg_expand (J : Finset (Fin p)) (v : Fin p → ℝ) :
    linLayer P F s J v = ∑ j,linLayer P F s J (unit j)*v j := by
  simp only [linLayer,leg,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l _
  simp [unit,ite_mul,mul_comm]

def linearArray (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s β : ℝ) (j : Fin p) :=
  β * linearResponse n P F s (unit j)

theorem linear_expand (n : ℕ) (v : Fin p → ℝ) :
    β * linearResponse n P F s v = ∑ j,linearArray n P F s β j*v j := by
  have a := affine_rows (fun J i => linLayer P F s J (unit i)) v (truncOrder (rate n p))
  simp only [← leg_expand] at a
  unfold linearArray linearResponse
  rw [a,mul_sum]
  simp only [mul_assoc]

/-- The response of the multiplier displacement to the linear statistic.
The two existing arrays remain fixed. -/
def fittedWeights (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s β l : ℝ) (hl : 0 < l)
    (size : mass (linearArray n P F s β) ≤ √l) : Weights (Triple p) p :=
  { responseWeights n P F s l with
    l := fun i => linearArray n P F s β i / √l
    l1 := mass_div _ (sqrt_pos.mpr hl) size }

theorem fitted_linear (hl : 0 < l)
    (size : mass (linearArray n P F s β) ≤ √l) (v : Fin p → ℝ) :
    β * linearResponse n P F s v =
    √l * (fittedWeights n P F s β l hl size).lin v := by
  rw [linear_expand]
  simp only [fittedWeights,Weights.lin,scalar,applySum,mul_sum]
  apply sum_congr rfl
  intro j _
  have u := sqrt_pos.mpr hl
  field_simp <;> ring

theorem fitted_response (hl : 0 < l)
    (size : mass (linearArray n P F s β) ≤ √l) (x : Rows n p) (d : ℝ) :
    ResponseMatch (fittedWeights n P F s β l hl size) P F x x s l
      (d*responseScale n P F s l) d :=
  effective_match hl d s x P F

#print axioms fitted_linear
end OrdinaryWildThreeHalves.Calibration.Endpoints
