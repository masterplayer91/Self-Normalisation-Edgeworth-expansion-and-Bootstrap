import SelfNormalized.Section821OneTensor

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

def populationLayer (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (J:Finset (Fin p)):ℝ:=
  if J=∅ then 1 else
    let h:=coreIndex J
    let R:=fun i=>A (h i)
    let V:=fitDual P h R
    let E:=fitFactor R ⁻¹' orthant (flatCut t)
    (fitStd p).real E+∑i,∑j,∑l,Trilinear.tensor V t E i j l*
      (Section813.popTriple P (h i) (h j) (h l)/√n)

/-- Fixed truncated inclusion-exclusion sum of the Gaussian and the
population skew corrections. -/
def populationBase (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ):=affinePartial (populationLayer n P A t) (truncOrder (rate n p))

def randomBase (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (y:Rows n p) (t:ℝ):=affinePartial (randomLayer P A y t) (truncOrder (rate n p))

theorem full_layer_split (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ) (J:Finset (Fin p)):
    fullTerm P A x t J=randomLayer P A x t J+gramLayer P A t J (gramDiff P x):=by
  by_cases h:J=∅
  · simp [fullTerm,randomLayer,gramLayer,h]
  simp only [fullTerm,if_neg h,signedRawOrthant,signed_split,randomLayer,gramLayer]
  rfl

theorem noise_layer_split (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ) (J:Finset (Fin p)):
    noiseTerm P A x w t J=randomLayer P A (resample x w) t J+
      gramLayer P A t J (gramDiff P x+gramNoise id x w):=by
  by_cases h:J=∅
  · simp [noiseTerm,randomLayer,gramLayer,h]
  rw [map_add,←add_assoc]
  simp only [noiseTerm,if_neg h,randomLayer,gramLayer]
  rfl

theorem full_split (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (t:ℝ):
    fullCDF P A x t=randomBase P A x t+gramResponse n P A t (gramDiff P x):=by
  simp only [fullCDF,randomBase,affinePartial,affineLayer,full_layer_split,gramResponse,
    sum_add_distrib,mul_add,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

theorem noise_split (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (x:Rows n p) (w:Vec n) (t:ℝ):
    noiseCDF P A x w t=randomBase P A (resample x w) t+
      gramResponse n P A t (gramDiff P x+gramNoise id x w):=by
  simp only [noiseCDF,randomBase,affinePartial,affineLayer,noise_layer_split,gramResponse,
    sum_add_distrib,mul_add,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]

def projected (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (t:ℝ) (D:Table p):=max 0 (min 1 (populationBase n P A t+gramResponse n P A t D))

theorem clamp_add (a b d:ℝ):
    |max 0 (min 1 (a+d))-max 0 (min 1 (b+d))|≤|a-b|:=by
  simp only [max_def,min_def];split_ifs <;> rw [abs_le] <;>
    constructor <;>linarith [le_abs_self (a-b),neg_le_abs (a-b)]

end OrdinaryWildThreeHalves.EvenFit.One
