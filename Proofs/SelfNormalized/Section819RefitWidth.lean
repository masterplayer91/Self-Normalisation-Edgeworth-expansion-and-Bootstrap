import SelfNormalized.Section819OneResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

namespace One
open Section811.Bridge
variable {C C₁ C₂ V z s:ℝ} {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}

/-- Actual joint experiment for the second fit, sharing a single original sample mean. -/
def resampledCost (ν:ProbabilityMeasure ℝ) (P:ProbabilityMeasure (Vec p))
    (f:Rows n p→ℝ) (K:ℝ):Prop:=
  Charge ((sample P n).prod (sample ν n)) (fun z=>f (resample z.1 z.2)) K

theorem refit_price (mn:0≤M) (cp:0≤C) (c₁:C₁≤C) (c₂:C₂≤C)
    {J:Fin k→Fin p} (V:ℝ)
    (q:resampledCost (n:=n) ν P (blockFourth J) (k*C₁))
    (e:∀j,resampledCost (n:=n) ν P (fun x=>(av J x j)^2) (C₁/n))
    (g:∀j l,resampledCost (n:=n) ν P
      (fun x=>(raw J x j l-pop J P j l)^2) (C₂/n)):
    resampledCost (n:=n) ν P (width V (pop J P) J) (price n k V (M+1) C 0):=by
  let μ:=(sample P n).prod (sample ν n)
  let y:=fun z:Rows n p×Vec n=>resample z.1 z.2
  have u:C≤exp (2*C):=by linarith only [add_one_le_exp (2*C),cp]
  have v:C≤exp (2*C)*(M+1):=
    u.trans (le_mul_of_one_le_right (exp_nonneg _) (le_add_of_nonneg_left mn))
  have q':Charge μ (fun z=>blockFourth J (y z)) (k*(exp (2*C)*(M+1))):=
    ⟨q.meas,q.nn,q.int,q.est.trans (mul_le_mul_of_nonneg_left (c₁.trans v) (Nat.cast_nonneg _))⟩
  have e'(j:Fin k):Charge μ (fun z=>(av J (y z) j)^2) (varianceCost n 1 C 0):=by
    refine ⟨(e j).meas,(e j).nn,(e j).int,(e j).est.trans ?_⟩
    apply le_trans _ (le_add_of_nonneg_right (show 0≤2*(exp (2*C)*|(0:ℝ)| *((1+1)/2))^2 by positivity))
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have g'(j l:Fin k):Charge μ (fun z=>(raw J (y z) j l-pop J P j l)^2)
      (varianceCost n (M+1) C 0):=by
    refine ⟨(g j l).meas,(g j l).nn,(g j l).int,(g j l).est.trans ?_⟩
    unfold varianceCost
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have g₀:Charge μ (fun z=>total (raw J (y z)-pop J P)) (k*(k*varianceCost n (M+1) C 0)):=
    sum_charge (f:=fun j z=>∑ l,(raw J (y z) j l-pop J P j l)^2) (fun j=>
      sum_charge (f:=fun l z=>(raw J (y z) j l-pop J P j l)^2) (g' j))
  have e₀:Charge μ (fun z=>energy (av J (y z))) (k*varianceCost n 1 C 0):=
    sum_charge (f:=fun j z=>(av J (y z) j)^2) e'
  exact ((q'.mul (div_nonneg (fourth_nn _ _) (Nat.cast_nonneg n))).add
      (g₀.mul (by positivity : 0≤2+16*V^4))).add (e₀.mul (by positivity : 0≤16*V^2))

end One

end OrdinaryWildThreeHalves.EvenFit
