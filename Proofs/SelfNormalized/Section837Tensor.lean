import SelfNormalized.Section837Actual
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

/-- The contraction of a Gram response with a dyad. -/
def basisTable (a b : Fin p) : Table p :=
  fun i j => if a=i ∧ b=j then 1 else 0

theorem gram_contract (f : Table p →ₗ[ℝ] ℝ) (v : Fin p → ℝ) :
    f (outer v) = ∑ i,∑ j,f (basisTable i j)*(v i*v j) := by
  have he : outer v = ∑ i,∑ j,(v i*v j) • basisTable i j := by
    funext a b
    simp [Finset.sum_apply,Pi.smul_apply,basisTable,outer,ite_and,mul_ite]
  rw [he]
  simp only [map_sum,map_smul,smul_eq_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => mul_comm _ _

theorem cubic_finset {δ : Type*} (I : Finset δ)
    (g : δ → (Fin p → ℝ) → ℝ) (hg : ∀ i,Cubic (g i)) :
    Cubic (fun u => ∑ i ∈ I,g i u) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    intro u
    simp [EvenFit.One.Trilinear.coeff]
  | @insert a I h ih =>
    simp only [sum_insert h]
    exact (hg a).add ih

def rowTerm (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (s : ℝ) (J : Finset (Fin p)) (u : Fin p → ℝ) : ℝ :=
  if J=∅ then 0 else
    let h:=coreIndex J
    let R:=fun i=>F (h i)
    let V:=fitDual P h R
    let E:=fitFactor R ⁻¹' orthant (flatCut s)
    ∑a,∑b,∑c,tensor V s E a b c*(u (h a)*u (h b)*u (h c))

def rowFunction (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) (u : Fin p → ℝ) :=
  affinePartial (fun J => rowTerm P F s J u) (truncOrder (rate n p))

theorem row_cubic (n : ℕ) (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (s : ℝ) : Cubic (rowFunction n P F s) := by
  unfold rowFunction affinePartial affineLayer
  apply cubic_finset
  intro m
  apply Cubic.smul
  apply cubic_finset
  intro J
  unfold rowTerm
  by_cases e : J = ∅
  · simp only [if_pos e]
    intro u
    simp [EvenFit.One.Trilinear.coeff]
  simp only [if_neg e]
  apply Cubic.sum
  intro a
  apply Cubic.sum
  intro b
  apply Cubic.sum
  intro c
  apply Cubic.smul
  exact monomial _ _ _

theorem cubic_contract (i : Fin n) :
    cubicResponse P F x s i = rowFunction n P F s (fun j => centered x i j/√(n:ℝ)) := rfl

#print axioms row_cubic
end OrdinaryWildThreeHalves.Calibration.Endpoints
