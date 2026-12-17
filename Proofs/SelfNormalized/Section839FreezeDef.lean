import SelfNormalized.Section839Price
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open EvenFit.One.Refit (approximation)
def Freeze (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (ν:ProbabilityMeasure ℝ)
    (n:ℕ) (s l b C W X U:ℝ) (d:Vec p):Prop:=
  let D:=logSize n p
  let r:=logSize 1 p
  ∀ (y:Rows n p) (β:ℝ), Columns P y D C d → Paid P F y s β ν D C b →
  ∀ (J:Finset (Fin p)),J.Nonempty →
  let z:=∑i∈J,d i
  b≤z → z≤1 → ∀ (t:ℝ) (v:Vec J.card),
    |t-s| * √r ≤ X*√b → l≤t → t≤s+1/√r →
    (∀i, l≤v i) → (∀i,v i≤s+1/√r) → (∀i,√r*|v i-t|≤W*z) →
    |approximation P F (ordered J) y t s β ν (fun i=>F (ordered J i)) v -
      frozen P F y s β t ν J| ≤ z*cover (padded F l) U J

end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
