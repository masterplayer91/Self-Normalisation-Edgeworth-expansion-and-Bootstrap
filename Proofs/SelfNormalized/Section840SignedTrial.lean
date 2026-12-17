import SelfNormalized.Section840SignedPhase
import SelfNormalized.Section840CoreCenter
import SelfNormalized.Section840SignedTarget
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


open Calibration.Base (sample)
open Section811
open WildOrthantGeometry (orthant)
def signedZ (n:ℕ) (ε:ℝ) (a:Fin k→ℂ) (J:Fin k→Fin p) (x:Vec p) := (ε:ℂ)*Z n a J x

def retainAll (n:ℕ) (J:Fin k→Fin p) (h:Vec p→ℝ) (H T:ℝ) :=
  {x:Rows n p | ∀i,x i∈guard J h H T}

theorem retain_meas (n:ℕ) (J:Fin k→Fin p) (hm:Measurable h) (H T:ℝ) :
    MeasurableSet (retainAll n J h H T) := by
  unfold retainAll;rw [Set.setOf_forall]
  exact MeasurableSet.iInter fun i=>(measurable_pi_apply i) (guard_meas J hm H T)

def movingEvent (J:Fin k↪Fin p) (s:ℝ) (h:Vec p→ℝ) (x:Rows n p) :=
  trial J s (motion h) (1,x)

theorem movingEvent_meas (n:ℕ) (J:Fin k↪Fin p) (s:ℝ) (hm:Measurable h) :
    Measurable (movingEvent (n:=n) J s h):=
  (trial_meas J s (motion_meas n hm)).comp (measurable_const.prodMk measurable_id)

def retainedPlus (n:ℕ) (P:ProbabilityMeasure (Vec p)) (J:Fin k↪Fin p) (h:Vec p→ℝ)
    (H T s:ℝ) (v:ℝ≥0) (q:Vec k) :=
  ∫y in orthant q, smDens (sample P n) ((retainAll n J h H T).indicator fun _=>1)
    (movingEvent J s h) v y

#print axioms movingEvent_meas
end OrdinaryWildThreeHalves.EvenFit.Signed
