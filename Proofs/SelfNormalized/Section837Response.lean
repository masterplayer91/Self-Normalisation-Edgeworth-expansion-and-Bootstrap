import SelfNormalized.Section837Tensor
import SelfNormalized.Section837Event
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
abbrev Triple (p : ℕ) := Fin p × Fin p × Fin p
variable (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s l : ℝ)

/-- The last coordinate of a quadratic label repeats the first. -/
def qArray (a : Triple p) :=
  if a.2.2 = a.1 then gramResponse n P F s (basisTable a.1 a.2.1)/l else 0

def cArray (a : Triple p) :=
  EvenFit.One.Trilinear.coeff (rowFunction n P F s) a.1 a.2.1 a.2.2 / (l*√l)

def responseScale := 1 + mass (qArray n P F s l) + mass (cArray n P F s l)

theorem responseScale_pos : 0 < responseScale n P F s l :=
  add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg one_pos (mass_nn _)) (mass_nn _)

theorem mass_div (v : ι → ℝ) (hr : 0 < R) (hh : mass v ≤ R) :
    mass (fun i => v i / R) ≤ 1 := by
  simp only [mass,abs_div,abs_of_pos hr,← Finset.sum_div]
  exact (div_le_one hr).mpr hh

def responseWeights : Weights (Triple p) p where
  i a := a.1
  j a := a.2.1
  k a := a.2.2
  q a := qArray n P F s l a / responseScale n P F s l
  c a := cArray n P F s l a / responseScale n P F s l
  l _ := 0
  q1 := by
    apply mass_div _ (responseScale_pos ..)
    unfold responseScale
    linarith only [mass_nn (cArray n P F s l)]
  c1 := by
    apply mass_div _ (responseScale_pos ..)
    unfold responseScale
    linarith only [mass_nn (qArray n P F s l)]
  l1 := by simp [mass]

theorem response_quad (hl : 0 < l) (v : Fin p → ℝ) :
    gramResponse n P F s (outer v) = responseScale n P F s l *
      (l * (responseWeights n P F s l).forms.quad v) := by
  rw [gram_contract]
  simp only [Forms.quad,applySum,Weights.forms,responseWeights,Fintype.sum_prod_type,
    qArray,ite_div,zero_div,ite_mul,zero_mul,Finset.sum_ite_eq',mem_univ,if_true,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  have hs := responseScale_pos n P F s l
  field_simp <;> ring

theorem response_cube (hl : 0 < l) (v : Fin p → ℝ) :
    rowFunction n P F s v = responseScale n P F s l *
      (l * √l * (responseWeights n P F s l).forms.cube v) := by
  conv_lhs => rw [row_cubic n P F s v]
  simp only [Forms.cube,applySum,Weights.forms,responseWeights,Fintype.sum_prod_type,
    cArray,mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  have hs := responseScale_pos n P F s l
  have sl := sqrt_pos.mpr hl
  field_simp <;> ring

#print axioms response_quad
#print axioms response_cube
end OrdinaryWildThreeHalves.Calibration.Endpoints
