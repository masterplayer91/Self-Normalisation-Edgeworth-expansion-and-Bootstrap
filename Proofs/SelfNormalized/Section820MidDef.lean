import SelfNormalized.Section818Core
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2400000

variable {n p:ℕ} {M κ K c b b₀ B Q H D:ℝ} {ν:ProbabilityMeasure ℝ} {P:ProbabilityMeasure (Vec p)}

/-- Simultaneous bounds on the intersection of the two retained sets. -/
def BothGoodMid (P:ProbabilityMeasure (Vec p)) (b₀ c Q:ℝ) (x y:Rows n p) : Prop :=
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let mid:=c*√n/(m*√D)
  let z:=fun (i:Fin n) (j:Fin p)=>cut mid (y i j)/√n
  (∀j l:Fin p,x∉omittedColumn b₀ j→y∉omittedColumn c j→x∉omittedColumn b₀ l→y∉omittedColumn c l→
    |(∑i,z i j*z i l) - ∫y,y j*y l ∂(P:Measure (Vec p))|≤Q/(m*D)) ∧
  (∀j:Fin p,x∉omittedColumn b₀ j→y∉omittedColumn c j→(∑i,|z i j|^3)≤Q/(m^2*(√D)^3)) ∧
  (∀j:Fin p,x∉omittedColumn b₀ j→y∉omittedColumn c j→|(∑i,y i j)/(n:ℝ)|≤Q*√D/√n)


/-- Auxiliary raw-product mask allowing the middle interval a constant budget H. -/
def looseOmitted (c H:ℝ) (j:Fin p) : Set (Rows n p) :=
  let D := logSize n p
  let m : ℝ := truncOrder (rate n p)
  {x | omitted (fun i => x i j)
    (c*√(n:ℝ)/(m*D)) (c*√(n:ℝ)/(m*√D)) (c*√(n:ℝ)/√D) (H/(m*D))}

def LooseGoodMid (P:ProbabilityMeasure (Vec p)) (c H Q:ℝ) (x:Rows n p) : Prop :=
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let mid:=c*√n/(m*√D)
  let z:=fun (i:Fin n) (j:Fin p)=>cut mid (x i j)/√n
  (∀j l:Fin p,x∉looseOmitted c H j→x∉looseOmitted c H l→
    |(∑i,z i j*z i l) - ∫y,y j*y l ∂(P:Measure (Vec p))|≤Q/(m*D)) ∧
  (∀j:Fin p,x∉looseOmitted c H j→(∑i,|z i j|^3)≤Q/(m^2*(√D)^3)) ∧
  (∀j:Fin p,x∉looseOmitted c H j→|(∑i,x i j)/(n:ℝ)|≤Q*√D/√n)



end OrdinaryWildThreeHalves.EvenFit.One
end
