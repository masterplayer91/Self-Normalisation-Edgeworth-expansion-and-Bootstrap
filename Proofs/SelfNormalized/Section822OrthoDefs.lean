import SelfNormalized.Section822Mixture
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}

variable {K E v S:ℝ} [NeZero n] [NeZero p]
open Section811
open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

def retainedOrthant (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p)
    (h:Vec p→ℝ) (H T s:ℝ) (v:ℝ≥0) (q:Vec k) :=
  ∫y in orthant q, smDens (bothRows P n) (share J h H T) (trial J s (motion h)) v y

def normalOrthant (A:Fin k→Vec p) (v:ℝ≥0) (q:Vec k) :=
  ∫y in orthant q, smDens (fitStd p) (fun _=>1) (fitFactor A) v y

def contourSize (k:ℕ) (κ Y:ℝ) := 2 * (((1/κ)/κ) * ((k:ℝ) * Y^2) + k)
def geom (κ U:ℝ) := 2 * exp (U/2) * exp (1+(1/κ)/2) * √(π / ((1/U)/2))

def jitterV (n p k:ℕ) (L ρ:ℝ) : ℝ≥0 :=
  ⟨Motion.jitter n k L (slack ρ) (logSize n p),by unfold Motion.jitter;positivity⟩

def priceOrtho (n p k:ℕ) (K E c L M a κ U Y ρ:ℝ) :=
  exp ((jitterV n p k L ρ:ℝ)*contourSize k κ Y/2) * integralK n p k K E c L M a *
    geom κ U^k

theorem delta_nn (n:ℕ) (kn:0≤K) (en:0≤E) (ln:0≤L) (mn:0≤M) (c a v S:ℝ)
    (ξ:EuclideanSpace ℝ (Fin k)) :
    0≤delta n p k K E c L M a v S ξ := by
  have q:=costK_nn n p k kn en c ln mn
  unfold delta Motion.major fitDelta fitGauss fitAbsorb
  positivity

end OrdinaryWildThreeHalves.EvenFit.Signed
