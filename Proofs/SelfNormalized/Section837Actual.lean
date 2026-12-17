import SelfNormalized.Section837Proxy
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 4500000
variable {k n p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ U c t s z L b q : ℝ}
namespace EvenFit.One.Refit
open Trilinear (cubicResponse centeredCDF)
section

variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k→Fin p) (x:Rows n p) (t q α:ℝ)
def refitTrial (w:Vec n) : Vec k := fun j=>
  fitTrial J x t (1,w) j + α*(centeredCDF P A x w q-fullCDF P A x q)

end
section
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t q α:ℝ) (θ y:Vec k)
def coeff (ν:ProbabilityMeasure ℝ) (i:Fin n) (j:Fin k):=
  centeredDesign J x i j*α*(gramResponse n P A q (outer (x i))/(n:ℝ)+
    cubicResponse P A x q i*(∫w:ℝ,w^4 ∂(ν:Measure ℝ)))
def density (ν:ProbabilityMeasure ℝ) (D:Fin k→Vec p) (z:Vec p):=
  fitSigned D (raw J x-pop J P) t J x z+
  ∑i,∑j,∑l,coeff P A J x q α ν i j*fitQuadratic (D j) (D l) z

end
section
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

def actual (ν:ProbabilityMeasure ℝ) (q:Vec k):=
  (sample ν n).real (refitTrial P F J x t r α ⁻¹' orthant q)

def approximation (ν:ProbabilityMeasure ℝ) (A:Fin k→Vec p) (q:Vec k):=
  ∫z in fitFactor A ⁻¹' orthant q,density P F J x t r α ν (fitDual P J A) z ∂fitStd p

def sizeL2 (ν:ProbabilityMeasure ℝ) (A:Fin k→Vec p):=
  √(∫z,density P F J x t r α ν (fitDual P J A) z^2 ∂fitStd p)

end
end EvenFit.One.Refit
end OrdinaryWildThreeHalves
end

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

/-- Common representation for the two response coefficients. The
actual inverse slope is β. The marked sum uses the rescaled α. -/
def ResponseMatch (P : ProbabilityMeasure (Fin p → ℝ)) (F : Matrix (Fin p) (Fin p) ℝ)
    (x y : Rows n p) (s l α β : ℝ) : Prop :=
  ∀ i, β*(gramResponse n P F s (EvenFit.outer (y i))/(n:ℝ)) = α*markQuad w l x i ∧
       β*cubicResponse P F y s i = α*markCube w l x i

theorem zero_response : ResponseMatch w P F x y s l 0 0 := by
  intro i
  simp

theorem scale_response (h : ResponseMatch w P F x y s l α β) (a : ℝ) :
    ResponseMatch w P F x y s l (a*α) (a*β) := by
  intro i
  simp only [mul_assoc,(h i).1,(h i).2,and_self]

theorem displacement_eq (h : ResponseMatch w P F x y s l α β) (v : Fin n → ℝ) :
    β * (centeredCDF P F y v s - fullCDF P F y s) = impulse w l α x v := by
  rw [← neg_sub,EvenFit.One.Band.proxy_rows, neg_neg, mul_sum]
  apply sum_congr rfl
  intro i _
  unfold markTerm
  rw [mul_add,←mul_assoc,←mul_assoc β,(h i).1,(h i).2]

#print axioms displacement_eq
end OrdinaryWildThreeHalves.Calibration.Endpoints
