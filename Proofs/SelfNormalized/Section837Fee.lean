import SelfNormalized.Section837Event
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 4500000
variable {k n p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ U c t s z L b q : ℝ}
namespace EvenFit.One.Refit
open Trilinear (cubicResponse)
section
variable (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t q α:ℝ) (θ y:Vec k)
def marksFee (B:ℝ) :=
  ∑ i,polyCost B ((α:ℂ)*((gramResponse n P A q (outer (x i))/(n:ℝ):ℝ):ℂ))
    ((α:ℂ)*(cubicResponse P A x q i:ℂ))^2

def frequencyFee (J:Fin k→Fin p) (V:ℝ) :=
  (3*price+18*(V^2*(2*k)))*(8*(V^4*(16*k*blockFourth J x/n)+V^2*marksFee P A x q α B))
def allowance (B V:ℝ) :=
  4*exp 1*(frequencyFee (B:=B) P A x q α J V+width V (pop J P) J x)

end
def smoothingCost (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
    (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ) (ν:ProbabilityMeasure ℝ) (A:Fin k→Vec p)
    (c κ T d v:ℝ) :=
  (√(k*fitStripPrice (fitDecay (exp (-2)*c) κ) T d)+k*(v/d^2))+
  sizeL2 P F J x t r α ν A*(√(k*(2*d/√(2*π)))+k*(v/d^2))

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

theorem marksFee_eq (h : ResponseMatch w P F x y s l α β) (B : ℝ) :
    marksFee P F y s β B = markSum w B l α x := by
  unfold marksFee markSum
  apply sum_congr rfl
  intro i _
  simp only [← Complex.ofReal_mul,(h i).1,(h i).2]

theorem frequencyFee_eq (h : ResponseMatch w P F x y s l α β) (B V : ℝ)
    (J : Finset (Fin p)) :
    frequencyFee (B:=B) P F y s β (ordered J) V = freq J y V (markSum w B l α x) := by
  rw [frequencyFee, marksFee_eq w h]
  rfl

theorem allowance_eq (h : ResponseMatch w P F x y s l α β) (B V : ℝ)
    (J : Finset (Fin p)) :
    allowance P F (ordered J) y s β B V =
      4*exp 1*(freq J y V (markSum w B l α x) +
        EvenFit.width V (EvenFit.pop (ordered J) P) (ordered J) y) := by
  rw [allowance, frequencyFee_eq w h]

theorem smoothing_eq (h : ResponseMatch w P F x y s l α β)
    (ν : ProbabilityMeasure ℝ) (t c κ T d v : ℝ) (J : Finset (Fin p)) :
    smoothingCost P F (ordered J) y t s β ν (fun i => F (ordered J i)) c κ T d v =
      removePrice J.card (EvenFit.fitDecay (exp (-2)*c) κ) T d v
        (densityNorm w P F ν x y J l α t) := by
  rw [smoothingCost,norm_eq w h]
  rfl

#print axioms smoothing_eq
#print axioms allowance_eq
end OrdinaryWildThreeHalves.Calibration.Endpoints
