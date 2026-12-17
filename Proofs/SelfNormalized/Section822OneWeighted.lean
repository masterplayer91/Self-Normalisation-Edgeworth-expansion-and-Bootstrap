import SelfNormalized.Section822OneCubic

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)

namespace Trilinear

def weightedLayer (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 1 else
    let h:=coreIndex J
    let R:=fun i=>A (h i)
    let V:=fitDual P h R
    let E:=fitFactor R ⁻¹' orthant (flatCut t)
    (fitStd p).real E+∑i,∑j,∑l,Trilinear.tensor V t E i j l*
      (weightedMoment x w (h i) (h j) (h l))


def weightedBase (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):=affinePartial (weightedLayer P A x w t) (truncOrder (rate n p))

def centeredCDF (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):=
  weightedBase P A x w t + gramResponse n P A t (gramDiff P x+gramNoise id x w)

def centeredFormula (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):=max 0 (min 1 (centeredCDF P A x w t))

theorem weighted_layer_distance [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t)
    (x:Rows n p) (w:Vec n) (J:Finset (Fin p)):
    |randomLayer P A (resample x w) t J-weightedLayer P A x w t J|≤
    price κ U L*√(logSize n p)^3*(weight A s (exp 7) J*(1+J.card)^3*centeringBlock J (x,w)):=by
  by_cases h:J=∅
  · subst J; simp [randomLayer,weightedLayer,centeringBlock]
  simp only [randomLayer,weightedLayer,if_neg h,skew_identity,
    add_sub_add_left_eq_sub,←sum_sub_distrib,←mul_sub]
  rw [←mul_assoc,centeringBlock,mul_sum]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro i _
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro j _
  rw [mul_sum]
  apply (abs_sum_le_sum_abs ..).trans;apply sum_le_sum;intro l _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (tensor_weight data kp up A fac tu sn st J i j l) (abs_nonneg _)

def weightedError (A:Matrix (Fin p) (Fin p) ℝ)
    (κ U L s:ℝ) (x:Rows n p) (w:Vec n):=
  price κ U L*√(logSize n p)^3*centeringBill A s (x,w)

/-- One width covers all radii, even after the shift by an arbitrary
Gram correction which can depend on the radius. -/
theorem weighted_distance [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (tu:|t|≤L*√(logSize n p)) (sn:0≤s) (st:s≤t) (x:Rows n p) (w:Vec n):
    |randomBase P A (resample x w) t-weightedBase P A x w t|≤weightedError A κ U L s x w:=by
  refine (partial_bound _ _ _).trans ?_
  rw [weightedError,centeringBill,mul_sum]
  exact sum_le_sum fun J _=>weighted_layer_distance data kp up A fac tu sn st x w J


def centeringPrice (κ U L η M B:ℝ):=
  price κ U L*sumBudget U η (exp 7)*(3*(1+34*(16*B^4*M)))

theorem weighted_charge [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)} {η:ℝ}
    (wt:weightClass ν B) (data:dataClass P M κ U)
    (kp:0<κ) (up:0<U) (mn:0≤M) (ep:0<η)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) (L:ℝ):
    Charge ((sample P n).prod (sample ν n))
      (fun z=>weightedError A κ U L s z.1 z.2)
      (centeringPrice κ U L η M B*(√(logSize n p)^3/n)):=by
  have fn:=mul_nonneg (price_nn kp U L) (pow_nonneg (sqrt_nonneg (logSize n p)) 3)
  have j:=centering_total data up ep A fac cent ((sample P n).prod (sample ν n))
    (x:=id) (show 0≤3*(1+34*(16*B^4*M))/n by positivity) (centering_charge wt data)
  have f:=j.mul fn
  exact ⟨f.meas,f.nn,f.int,f.est.trans_eq (by unfold centeringPrice;ring)⟩

end Trilinear

end OrdinaryWildThreeHalves.EvenFit.One
