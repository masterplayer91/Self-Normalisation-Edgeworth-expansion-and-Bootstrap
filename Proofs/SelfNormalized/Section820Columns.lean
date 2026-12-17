import SelfNormalized.Section819OneResult
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

def agrees (b:ℝ) (x y:Rows n p):Prop:=
  ∀j∈keepColumns b x,∀i,x i j=y i j

theorem agrees.cost {b:ℝ} {x y:Rows n p} (h:agrees b x y) (P:ProbabilityMeasure (Vec p))
    (B L:ℝ) (J:Finset (Fin p)) (k:∀i,x∉omittedColumn b (coreIndex J i)) :
    fitBlockWidth P B L J x=fitBlockWidth P B L J y:=by
  have e(i l):x i (coreIndex J l)=y i (coreIndex J l):=
    h _ ((mem_keep b x _).mpr (k l)) i
  simp only [fitBlockWidth,width,blockFourth,total,Pi.sub_apply,energy,raw,av,e]

theorem agrees.means {b:ℝ} {x y:Rows n p} (h:agrees b x y) {P:ProbabilityMeasure (Vec p)}
    (g:GoodMid P b Q x):
    ∀j∈keepColumns b x, |(∑i,y i j)/(n:ℝ)| ≤ Q*√(logSize n p)/√n:=by
  intro j hj
  simpa only [h j hj] using g.2.2 j ((mem_keep b x j).mp hj)

theorem agrees.coeff {b:ℝ} {x y:Rows n p} (h:agrees b x y)
    (j:Fin p) (hj:j∈keepColumns b x):
    Scatter.coeff x j=Scatter.coeff y j:=by
  funext i
  simp only [Scatter.coeff,centeredDesign,h j hj]

end OrdinaryWildThreeHalves.EvenFit.One
