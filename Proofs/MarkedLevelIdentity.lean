import ZeroOmissionProbability
import HomogeneousRowWindow
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

theorem lin_mix {ι:Type*}[Fintype ι](k u v:ι→ℝ)(s t:ℝ):
    lin k (s • u+t • v)=s*lin k u+t*lin k v:=by
  unfold lin;rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_congr rfl;intro i _;simp;ring

theorem bil_mix {ι:Type*}[Fintype ι](g:ι→ι→ℝ)(u v:ι→ℝ)(s t:ℝ):
    CubeTensorMoments.bil g (s • u+t • v) (s • u+t • v)=s^2*CubeTensorMoments.bil g u u+
      s*t*(CubeTensorMoments.bil g u v+CubeTensorMoments.bil g v u)+t^2*CubeTensorMoments.bil g v v:=by
  unfold CubeTensorMoments.bil
  simp only [mul_add,mul_sum,←sum_add_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;simp;ring

def pairLevel {p:ℕ}(R:Entries p)(k:Fourth p)(g:Paired p)(v:PairRow p):RowPlane→ℝ:=
  let S:=pathScatter R v.1.2.1 v.2.2.1
  let U:=v.1.2.2.1;let V:=v.2.2.2.1
  levelForm (fun w=>lin (k (S w)) v.1.2.2.2) (fun w=>lin (k (S w)) v.2.2.2.2)
    (fun w=>CubeTensorMoments.bil (g (S w)) U U) (fun w=>CubeTensorMoments.bil (g (S w)) U V+CubeTensorMoments.bil (g (S w)) V U)
    (fun w=>CubeTensorMoments.bil (g (S w)) V V)

theorem path_at_zero {p:ℕ}(j:ℝ)(R H:Entries p)(v:PairRow p)(w:RowPlane):
    let E:PathDomain p:=(((0,v),w.1),w.2)
    let L:=v.1.2.1;let N:=v.2.2.1
    (totalMark j R E).2.1=pathScatter R L N w ∧
    pathQ j R H E=pathPrecision H R L N w ∧ pathMean j R E=pathShift R L N v.1.1 v.2.1 w:=by
  intro E L N
  have s:(totalMark j R E).2.1=pathScatter R L N w:=by funext i l;simp [totalMark,remainderScale,firstRow,secondRow,E,pathScatter,L,N]
  refine ⟨s,?_,?_⟩
  · funext i l;unfold pathQ;rw [s];simp [remainderScale,E,pathPrecision]
  · funext i;unfold pathMean;rw [s];rfl

theorem raw_level_at_zero {p:ℕ}(j:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a:ℝ)(k:Fourth p)(g:Paired p)(v:PairRow p)(w:RowPlane):
    let E:PathDomain p:=(((0,v),w.1),w.2)
    let T:=totalMark j R E
    rawRadius q a k g T.2.1 T.2.2.1 T.2.2.2=q (pathScatter R v.1.2.1 v.2.2.1 w,a+pairLevel R k g v w):=by
  intro E T
  have s:= (path_at_zero j R H v w).1
  unfold rawRadius;rw [s]
  let S:=pathScatter R v.1.2.1 v.2.2.1 w
  apply congrArg (fun d:ℝ=>q (S,a+d))
  change lin (k S) (w.1^4 • v.1.2.2.2+w.2^4 • v.2.2.2.2)+CubeTensorMoments.bil (g S)
    (w.1^3 • v.1.2.2.1+w.2^3 • v.2.2.2.1) (w.1^3 • v.1.2.2.1+w.2^3 • v.2.2.2.1)=pairLevel R k g v w
  rw [lin_mix,bil_mix];simp [S,pairLevel,levelForm,rowMonomial];ring

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.raw_level_at_zero
