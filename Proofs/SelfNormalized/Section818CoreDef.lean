import Theorem43SingleEven
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n p:ℕ} {M κ K c:ℝ} {P:ProbabilityMeasure (Vec p)}

/-- Deterministic bounds on the retained observations truncated at the
middle cutoff, and on the full retained column means. -/
def GoodMid (P:ProbabilityMeasure (Vec p)) (c Q:ℝ) (x:Rows n p) : Prop :=
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let mid:=c*√n/(m*√D)
  let z:=fun (i:Fin n) (j:Fin p)=>cut mid (x i j)/√n
  (∀j l:Fin p,x∉omittedColumn c j→x∉omittedColumn c l→
    |(∑i,z i j*z i l) - ∫y,y j*y l ∂(P:Measure (Vec p))|≤Q/(m*D)) ∧
  (∀j:Fin p,x∉omittedColumn c j→(∑i,|z i j|^3)≤Q/(m^2*(√D)^3)) ∧
  (∀j:Fin p,x∉omittedColumn c j→|(∑i,x i j)/(n:ℝ)|≤Q*√D/√n)

end OrdinaryWildThreeHalves.EvenFit
