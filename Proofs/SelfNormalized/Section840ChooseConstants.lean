import SelfNormalized.Section840CoreBase
import SelfNormalized.Section840ChooseRate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
variable {R:ℝ}
def rawFee (n:ℕ) (V B c R:ℝ) (i:ℕ) := fee c (2*V/√n) B i * R
def tax (n:ℕ) (V B c R:ℝ) := rawFee n V B c R 4 + rawFee n V B c R 3
def variation (c V B:ℝ) := 2*(1+exp c)*V*64+B
def fare (c K E R:ℝ) (i:ℕ) := cost c*(64*(2*K)^i + E)*R
def leading (c K E R:ℝ) :=
  exp 1 * (fare c K E R 4 + 16*K^4) + (exp 1 * fare c K E R 3)^2

theorem fare_nn (c:ℝ) (kn:0≤K) (en:0≤E) (rn:0≤R) (i:ℕ) : 0≤fare c K E R i :=
  mul_nonneg (mul_nonneg (cost_nn _) (by positivity)) rn

theorem leading_nn (kn:0≤K) (en:0≤E) (rn:0≤R) (c:ℝ) :
    0≤leading c K E R := by
  have t:=fare_nn c kn en rn 4
  unfold leading;positivity

def costK (n p k:ℕ) (K E c L M:ℝ) :=
  exp 1 * leading c (2*K) E (Motion.price k L M) * (rate n p)^2

theorem costK_nn (n p k:ℕ) (kn:0≤K) (en:0≤E) (c:ℝ) (ln:0≤L) (mn:0≤M) :
    0≤costK n p k K E c L M := by
  have q:=leading_nn (show 0≤2*K by positivity) en
    (show 0≤Motion.price k L M by unfold Motion.price;positivity) c
  unfold costK;positivity

def integralK (n p k:ℕ) (K E c L M a:ℝ) :=
  costK n p k K E c L M * (fitIntegral k a + 2*25^6)

def priceOrtho (n p k:ℕ) (K E c L M a κ U Y ρ:ℝ) :=
  exp ((jitterV n p k L ρ:ℝ)*contourSize k κ Y/2) * integralK n p k K E c L M a *
    geom κ U^k

end OrdinaryWildThreeHalves.EvenFit.Signed
