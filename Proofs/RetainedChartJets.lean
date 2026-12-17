import NativeDeletionGerm
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 600000
set_option maxRecDepth 1500

theorem retained_zero_chart {p:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(c:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v:Fin 0→RawRow p)(u:Fin 0→ℝ):
    retainedOrdinate z R H q a C c k g v u=referenceOrdinate 0 R H q a C c k g (((z,0),0),0):=by
  unfold retainedOrdinate referenceOrdinate pathQ pathMean manyPrecision manyMean
  simp [manyAxes,totalMark,firstRow,secondRow,remainderScale]

theorem retained_single_chart {p:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(c:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v:RawRow p)(t:ℝ):
    retainedOrdinate z R H q a C c k g ![v] ![t]=referenceOrdinate 1 R H q a C c k g (((z,(v,0)),t),0):=by
  unfold retainedOrdinate referenceOrdinate pathQ pathMean manyPrecision manyMean
  simp [manyAxes,totalMark,firstRow,secondRow,remainderScale,
    Fin.sum_univ_one]

theorem retained_pair_chart {p:ℕ}(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(c:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v w:RawRow p)(s t:ℝ):
    retainedOrdinate z R H q a C c k g ![v,w] ![s,t]=referenceOrdinate 2 R H q a C c k g (((z,(v,w)),s),t):=by
  unfold retainedOrdinate referenceOrdinate pathQ pathMean manyPrecision manyMean
  simp [manyAxes,totalMark,firstRow,secondRow,remainderScale,
    Fin.sum_univ_two,add_assoc]

theorem retained_single_jet {p:ℕ}(i:ℕ)(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(c:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v:RawRow p):
    iteratedDeriv i (fun t=>retainedOrdinate z R H q a C c k g ![v] ![t]) 0 / (i.factorial:ℝ)
      =paramRows i 0 (referenceOrdinate 1 R H q a C c k g) (z,v,0):=by
  simp [retained_single_chart,paramRows,rowCoefficient,partialY]

theorem retained_pair_jet {p:ℕ}(i j:ℕ)(z:ℝ)(R H:Entries p)(q:Entries p×ℝ→ℝ)(a C:ℝ)(c:Entries p→ℝ)(k:Fourth p)(g:Paired p)
    (v w:RawRow p):
    iteratedDeriv i (fun s=>iteratedDeriv j (fun t=>retainedOrdinate z R H q a C c k g ![v,w] ![s,t]) 0) 0 /
      ((i.factorial:ℝ)*(j.factorial:ℝ))=paramRows i j (referenceOrdinate 2 R H q a C c k g) (z,v,w):=by
  simp [retained_pair_chart,paramRows,rowCoefficient,partialY]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.retained_pair_jet
