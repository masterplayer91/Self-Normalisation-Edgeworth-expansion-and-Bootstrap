import SelfNormalized.Section837Polar
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant)
set_option maxHeartbeats 4500000
variable {k n p : ℕ} {ν : ProbabilityMeasure ℝ} {B M κ U c t s z L b q : ℝ}
namespace EvenFit.One

def fullTerm (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 1 else
    signedRawOrthant P (fun i=>A (coreIndex J i)) (coreIndex J) x t (flatCut t)

def fullCDF (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):=affinePartial (fullTerm P A x t) (truncOrder (rate n p))
def extract (J:Fin k→Fin p):Table p→ₗ[ℝ] Table k where
  toFun D i j:=D (J i) (J j)
  map_add' _ _:=rfl
  map_smul' _ _:=rfl

def gramLayer (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (J:Finset (Fin p)):Table p→ₗ[ℝ]ℝ:=
  if J=∅ then 0 else
    let h:=coreIndex J
    let R:=fun i=>A (h i)
    (orthantSlope (fitDual P h R) t (fitFactor R ⁻¹' orthant (flatCut t))).comp (extract h)

def gramResponse (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ):Table p→ₗ[ℝ]ℝ:=
  ∑i∈range (truncOrder (rate n p)), ((-1:ℝ)^i) •
    ∑J∈(univ:Finset (Fin p)).powersetCard i,gramLayer P A t J

def randomLayer (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (y:Rows n p) (t:ℝ) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 1 else
    let h:=coreIndex J
    let R:=fun i=>A (h i)
    baseSkew (fitDual P h R) (fitFactor R ⁻¹' orthant (flatCut t)) t h y

def randomBase (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (y:Rows n p) (t:ℝ):=affinePartial (randomLayer P A y t) (truncOrder (rate n p))

theorem full_layer_split (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (J:Finset (Fin p)):
    fullTerm P A x t J=randomLayer P A x t J+gramLayer P A t J (gramDiff P x):=by
  by_cases h:J=∅
  · simp [fullTerm,randomLayer,gramLayer,h]
  simp only [fullTerm,if_neg h,signedRawOrthant,signed_split,randomLayer,gramLayer]
  rfl

theorem full_split (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):
    fullCDF P A x t=randomBase P A x t+gramResponse n P A t (gramDiff P x):=by
  simp only [fullCDF,randomBase,affinePartial,affineLayer,full_layer_split,gramResponse,
    sum_add_distrib,mul_add,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

def gramNoise (J:Fin k→Fin p) (x:Rows n p) (w:Vec n):Table k:=
  fun i j=>(∑l,(w l^2-1)*(x l (J i)*x l (J j)))/(n:ℝ)
theorem noise_response (n:ℕ) (f:Table p→ₗ[ℝ] ℝ) (x:Rows n p) (w:Vec n):
    f (gramNoise id x w)=(∑i,(w i^2-1)*f (outer (x i)))/(n:ℝ):=by
  have eq:gramNoise id x w=(n:ℝ)⁻¹ • ∑i,(w i^2-1) • outer (x i):=by
    funext j l
    simp only [gramNoise,Pi.smul_apply,Finset.sum_apply,id_eq,outer,smul_eq_mul]
    ring
  rw [eq,map_smul,map_sum,smul_eq_mul]
  simp only [map_smul,smul_eq_mul]
  ring
theorem weighted_noise (f:Table p→ₗ[ℝ] ℝ) (x:Rows n p) (w:Vec n):
    f (gramNoise id x w)=∑i,(f (outer (x i))/n)*(w i^2-1):=by
  rw [noise_response,sum_div]
  exact sum_congr rfl fun _ _=>by ring

namespace Trilinear
def weightedMoment (x:Rows n p) (w:Vec n) (j l r:Fin p):=∑i,c3 x j l r i*w i^3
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
def cubicLayer (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (i:Fin n) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 0 else
    let h:=coreIndex J
    let R:=fun i=>A (h i)
    let V:=fitDual P h R
    let E:=fitFactor R ⁻¹' orthant (flatCut t)
    ∑a,∑b,∑c,tensor V t E a b c*c3 x (h a) (h b) (h c) i

def cubicResponse (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (i:Fin n):=
  affinePartial (cubicLayer P A x t i) (truncOrder (rate n p))

theorem layer_rows (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ) (J:Finset (Fin p)):
    weightedLayer P A x w t J-randomLayer P A x t J=
    ∑i,cubicLayer P A x t i J*(w i^3-1):=by
  by_cases h:J=∅
  · simp [weightedLayer,randomLayer,cubicLayer,h]
  simp only [weightedLayer,randomLayer,cubicLayer,if_neg h,skew_identity,
    add_sub_add_left_eq_sub,←sum_sub_distrib,←mul_sub,weightedMoment,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro b _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro c _
  apply sum_congr rfl;intro i _
  ring

theorem base_rows (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):
    weightedBase P A x w t-randomBase P A x t=
    ∑i,cubicResponse P A x t i*(w i^3-1):=by
  simp only [weightedBase,randomBase,cubicResponse,affinePartial,affineLayer,←sum_sub_distrib,
    ←mul_sub,layer_rows,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro a _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro J _
  apply sum_congr rfl;intro i _
  ring

/-- Exact signed rank difference, before projecting into [0,1].
The formula holds pointwise, including for thresholds chosen using w. -/
theorem centered_rows (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t q:ℝ):
    centeredCDF P A x w q-fullCDF P A x t =
      (fullCDF P A x q-fullCDF P A x t) +
      ∑i,((gramResponse n P A q (outer (x i))/n)*(w i^2-1)+
           cubicResponse P A x q i*(w i^3-1)):=by
  rw [sum_add_distrib,←weighted_noise,←base_rows,centeredCDF,full_split P A x q,map_add]
  ring

#print axioms centered_rows

end Trilinear

namespace Band
open Trilinear (cubicResponse centeredCDF)
theorem proxy_rows (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):
    fullCDF P A x t-centeredCDF P A x w t=
      -(∑i,((gramResponse n P A t (outer (x i))/n)*(w i^2-1)+
           cubicResponse P A x t i*(w i^3-1))):=by
  rw [←neg_sub]
  congr 1
  simpa only [sub_self,zero_add] using Trilinear.centered_rows P A x w t t

#print axioms proxy_rows
end Band
end EvenFit.One
end OrdinaryWildThreeHalves
