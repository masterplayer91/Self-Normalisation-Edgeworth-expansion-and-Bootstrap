import SelfNormalized.Section837Center
import SelfNormalized.Section837Fee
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
open EvenFit (fitQuadratic)
open EvenFit.One (fit_quadratic_mem)

def leg (G : Fin k → Fin p → ℝ) (E : Set (Fin p → ℝ)) (v : Fin k → ℝ) :=
  ∑ j,∑ l,v j * (∫ z in E,fitQuadratic (G j) (G l) z ∂fitStd p)

/-- Integrate the part of the fitted density caused by the scalar displacement. -/
theorem integrate_move (G : Fin k → Fin p → ℝ) (E : Set (Fin p → ℝ))
    (m : Fin n → Fin k → ℝ) (a : Fin n → ℝ) (h : (Fin p → ℝ) → ℝ)
    (hi : IntegrableOn h E (fitStd p)) :
    (∫ z in E,h z+∑ i,∑ j,∑ l,(m i j*a i)*fitQuadratic (G j) (G l) z ∂fitStd p) =
    (∫ z in E,h z ∂fitStd p)+∑ i,leg G E (m i)*a i := by
  let g := fun i j l z => (m i j*a i)*fitQuadratic (G j) (G l) z
  have a1 (i j l) : IntegrableOn (g i j l) E (fitStd p) :=
    (((fit_quadratic_mem (G j) (G l)).integrable (by norm_num)).const_mul _).integrableOn
  have a2 (i j) : IntegrableOn (fun z => ∑ l,g i j l z) E (fitStd p) :=
    integrable_finset_sum _ fun l _ => a1 i j l
  have a3 (i) : IntegrableOn (fun z => ∑ j,∑ l,g i j l z) E (fitStd p) :=
    integrable_finset_sum _ fun j _ => a2 i j
  rw [integral_add hi (integrable_finset_sum _ fun i _ => a3 i),
      integral_finset_sum _ fun i _ => a3 i]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [integral_finset_sum _ fun j _ => a2 i j,leg,sum_mul]
  apply sum_congr rfl
  intro j _
  rw [integral_finset_sum _ fun l _ => a1 i j l,sum_mul]
  apply sum_congr rfl
  intro l _
  unfold g
  rw [integral_const_mul]
  ring

def linLayer (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (J : Finset (Fin p)) (v : Fin p → ℝ) :=
  let h := coreIndex J
  let R := fun i => F (h i)
  leg (fitDual P h R) (fitFactor R ⁻¹' orthant (flatCut s)) (fun i => v (h i))

def rowPay (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (x : Rows n p) (s β : ℝ) (ν : ProbabilityMeasure ℝ) (i : Fin n) :=
  β*(gramResponse n P F s (outer (x i))/n+cubicResponse P F x s i*fourth ν)

def nominal (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (x : Rows n p) (s β : ℝ) (ν : ProbabilityMeasure ℝ) (J : Finset (Fin p)) :=
  if J = ∅ then 1 else
    approximation P F (ordered J) x s s β ν (fun i => F (ordered J i)) (flatCut s)

theorem nominal_split (J : Finset (Fin p)) :
    nominal P F x s β ν J = fullTerm P F x s J +
      ∑ i,linLayer P F s J (centeredDesign id x i)*rowPay P F x s β ν i := by
  by_cases e : J = ∅
  · subst J
    simp [nominal,fullTerm,linLayer,leg]
  let h := ordered J
  let A := fun i => F (h i)
  let G := fitDual P h A
  let E := fitFactor A ⁻¹' orthant (flatCut s)
  let f := EvenFit.One.fitSigned G (EvenFit.raw h x-pop h P) s h x
  have int : IntegrableOn f E (fitStd p) :=
    ((EvenFit.One.fit_signed_mem ..).integrable (by norm_num)).integrableOn
  simp only [nominal,fullTerm,if_neg e,approximation,density]
  have ec : EvenFit.One.Refit.coeff P F (ordered J) x s β ν =
      fun i j => centeredDesign (ordered J) x i j*rowPay P F x s β ν i := by
    funext i j
    exact mul_assoc _ _ _
  rw [ec]
  exact integrate_move G E (centeredDesign h x) (rowPay P F x s β ν) f int

#print axioms nominal_split
end OrdinaryWildThreeHalves.Calibration.Endpoints
