import SelfNormalized.Section818LinearGaussian
import SelfNormalized.Section818LinearIntegral
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)

def directionSlope (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (J:Finset (Fin p)) (o:Orient p) : Table p→ₗ[ℝ] ℝ :=
  let j:=coreIndex J
  let R:=fun i=>factor o A (j i)
  (orthantSlope (fitDual (law o P) j R) t (fitFactor R ⁻¹' orthant (flatCut t))).comp
    (rotateTable o j)

def layerSlope (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (S:Finset (Fin p)) (t:ℝ) (J:Finset (Fin p)):Table p→ₗ[ℝ]ℝ :=
  if J=∅ then 0 else if J⊆S then
    ((2:ℝ)^J.card/(2:ℝ)^p) • ∑o:Orient p, directionSlope P A t J o
  else 0

theorem one_entry {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) (t:ℝ) (J:Finset (Fin p)) (o:Orient p):
    signedRawOrthant (law o P) (fun i=>factor o A (coreIndex J i)) (coreIndex J)
      (rows o x) t (flatCut t)=
    upperIntersection (factor o A) J t + directionSlope P A t J o (gramDiff P x):=by
  unfold signedRawOrthant
  rw [slope_expansion,ordinary_Gaussian (rotated o P data) _ (factor_ok o fac),rotate_diff]
  rfl

theorem all_entries {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) (b:ℝ) {t:ℝ} (ht:0≤t) (J:Finset (Fin p)):
    affineTerm P A b x t J=intersection (gaussMask A (keepColumns b x) t) J+
      layerSlope P A (keepColumns b x) t J (gramDiff P x):=by
  by_cases j:J=∅
  · subst J
    have m(i):Measurable (fun z=>modulus (correlatedObservation A) z i):=by
      unfold modulus correlatedObservation;fun_prop
    unfold gaussMask
    rw [mask_atoms _ _ _ m]
    simp [affineTerm,layerSlope,maskMass,exceed]
  rw [mask_gauss _ _ ht]
  unfold affineTerm layerSlope
  rw [if_neg j,if_neg j]
  split_ifs
  · simp only [one_entry data A fac x,weight,mul_one,mul_add,avg,sum_add_distrib,
       LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,←mul_sum]
    ring
  · simp

def responseSlope (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (S:Finset (Fin p)) (t:ℝ) (m:ℕ):Table p→ₗ[ℝ]ℝ :=
  ∑i∈range m, ((-1:ℝ)^i) • ∑J∈(univ:Finset (Fin p)).powersetCard i,
    layerSlope P A S t J

theorem affine_eq {P:ProbabilityMeasure (Vec p)} (data:dataClass P M κ U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x:Rows n p) (b:ℝ) {t:ℝ} (ht:0≤t):
    affineCDF P A b x t=affinePartial (intersection (gaussMask A (keepColumns b x) t))
       (truncOrder (rate n p))+
      responseSlope P A (keepColumns b x) t (truncOrder (rate n p)) (gramDiff P x):=by
  simp only [affineCDF,affinePartial,affineLayer,all_entries data A fac x b ht,responseSlope,
    sum_add_distrib,mul_add,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

end OrdinaryWildThreeHalves.EvenFit
end
