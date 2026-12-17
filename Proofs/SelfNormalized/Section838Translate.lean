import SelfNormalized.Section838Winner
import SelfNormalized.Section838Secant
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open WildWinnerShift (translated_mass likelihood)
open WildCountSupport.ShiftedInversion (dot)
def shellEvent (A:Fin k→Vec p) (s:ℝ):=fitFactor A ⁻¹' orthant (flatCut s)
theorem shell_meas (A:Fin k→Vec p) (s:ℝ) : MeasurableSet (shellEvent A s):=
  (WildOrthantGeometry.orthant_meas _).preimage (measurable_factor A)
def likelihoodAt (v:Vec p) (d:ℝ) (w:Vec p):=exp (d*fitLinear v w-d^2*OrdinaryWildThreeHalves.energy v/2)
def dualSum (V:Fin k→Vec p):Vec p:=fun i=>∑j,V j i
def radialSlope (A V:Fin k→Vec p) (s:ℝ) :=
  -(∫ w in shellEvent A s,fitLinear (dualSum V) w ∂fitStd p)

theorem dualSum_energy (V:Fin k→Vec p) (hv:∀i,OrdinaryWildThreeHalves.energy (V i)≤1/κ):
    OrdinaryWildThreeHalves.energy (dualSum V)≤(k:ℝ)^2*(1/κ):=by
  have c(i:Fin p):(dualSum V i)^2≤(k:ℝ)*(∑j,V j i^2):=by
    simpa [dualSum] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin k => (1:ℝ)) (fun j=>V j i)
  refine (sum_le_sum (s:=univ) fun i _=>c i).trans ?_
  rw [←mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) fun j _=>hv j) (Nat.cast_nonneg k)).trans_eq ?_
  simp [sq,mul_assoc]


theorem radial (A V:Fin k→Vec p) (hd:∀i j,(∑l,V i l*A j l)=if i=j then 1 else 0)
    (s t:ℝ):
    (fitStd p).real (shellEvent A t) =
      ∫ w in shellEvent A s,likelihoodAt (dualSum V) (s-t) w ∂fitStd p:=by
  let v:=dualSum V
  let h:=fun i=>(s-t)*v i
  let E:=shellEvent A s
  have a(j):fitFactor A h j=s-t:=by
    have z:(∑i,v i*A j i)=1:=by
      unfold v dualSum
      simp only [sum_mul]
      rw [sum_comm]
      simp [hd]
    unfold fitFactor h
    rw [show (∑i,A j i*((s-t)*v i))=(s-t)*(∑i,v i*A j i) by
      rw [mul_sum];exact sum_congr rfl fun _ _=>by ring,z,mul_one]
  have b:{g | h+g∈E}=shellEvent A t:=by
    ext g
    change (∀i,s≤fitFactor A (h+g) i) ↔ (∀i,t≤fitFactor A g i)
    apply forall_congr';intro i
    rw [show fitFactor A (h+g) i=fitFactor A h i+fitFactor A g i by
      simp [fitFactor,mul_add,sum_add_distrib],a]
    constructor <;> intro u <;>linarith only [u]
  have c:=(translated_mass h E (shell_meas A s))
  rw [b] at c

  have eq(w:Vec p):likelihood h w=likelihoodAt v (s-t) w:=by
    unfold likelihood dot likelihoodAt fitLinear OrdinaryWildThreeHalves.energy h
    simp only [herm_one_real,mul_sum,sum_div]
    congr 2
    · exact sum_congr rfl fun i _=>by ring
    · exact sum_congr rfl fun i _=>by ring
  simp_rw [eq] at c
  exact c

theorem complete_sum (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):
    gaussianMaxCDF F s=affinePartial (fun J=>upperIntersection F J s) (p+2):=by
  let w:=gaussianAtoms F s
  have e : (fun J=>upperIntersection F J s)=joint w:=funext fun J=>(atoms_are_intersections F s J).symm
  have top:(univ:Finset (Fin p)).powersetCard (p+1)=∅:=by
    apply card_eq_zero.mp
    rw [card_powersetCard,card_univ,Fintype.card_fin,Nat.choose_eq_zero_of_lt (by omega)]
  have r : remMass w univ (p+1) ≤ layer (joint w) univ (p+1):=by
    rw [←rem_add];exact le_add_of_nonneg_right (rem_nn (atoms_pos F s) _ _)
  rw [layer,top,sum_empty] at r
  rw [e,←gaussian_avoid]
  change avoid w univ=partialSum (joint w) univ (p+1)
  rw [partial_exact,le_antisymm r (rem_nn (atoms_pos F s) _ _),mul_zero,add_zero]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
