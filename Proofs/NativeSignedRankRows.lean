import SpectralRankSymbol
import UniformPlainPrices
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube ProjectedSandwich
set_option maxHeartbeats 1000000
set_option maxRecDepth 2400

abbrev RankDraw (p:ℕ):=Vec p×Vec p
def rankCoupling {p}(P:RowLaw p):Measure (RankDraw p):=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
instance rankCoupling_probability {p}(P:RowLaw p):IsProbabilityMeasure (rankCoupling P):=by
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  unfold rankCoupling;infer_instance
def drawnRow {p}(R:Entries p)(A:Mat p)(x:RankDraw p)(b:Bool):RawRow p:=chosenRow R x.1 (A.mulVec x.2) b
def rankRow4 {p}(j C:ℝ)(q:FisherState p→ℝ)(e:Nuisance p)(A:Mat p)(b:Bool)(x:RankDraw p):ℝ:=
  rowCoefficient 4 0 (bareOmission j C q e (drawnRow e.1 A x b,chosenRow e.1 0 0 false))
def rankRow33 {p}(j C:ℝ)(q:FisherState p→ℝ)(e:Nuisance p)(A:Mat p)(b d:Bool)(x:RankDraw p×RankDraw p):ℝ:=
  rowCoefficient 3 3 (bareOmission j C q e (drawnRow e.1 A x.1 b,drawnRow e.1 A x.2 d))

theorem bare_unseen_row {p}(j C:ℝ)(q:FisherState p→ℝ)(e:Nuisance p)(v w u:RawRow p):
    rowCoefficient 4 0 (bareOmission j C q e (v,w))=rowCoefficient 4 0 (bareOmission j C q e (v,u)):=by
  have e1(t:ℝ):bareOmission j C q e (v,w) (t,0)=bareOmission j C q e (v,u) (t,0):=by
    have pc:pathQ j e.1 e.2.1 (((0,(v,w)),t),0)=pathQ j e.1 e.2.1 (((0,(v,u)),t),0):=by
      funext i k;simp [pathQ,totalMark,remainderScale,firstRow,secondRow]
    have mn:pathMean j e.1 (((0,(v,w)),t),0)=pathMean j e.1 (((0,(v,u)),t),0):=by
      funext i;simp [pathMean,totalMark,remainderScale,firstRow,secondRow]
    simp [bareOmission,referenceOrdinate,totalMark,remainderScale,firstRow,secondRow,pc,mn]
  unfold rowCoefficient partialY
  simp only [iteratedDeriv_zero,e1]

theorem bare_constant_trial {p}(j C:ℝ)(e:Nuisance p)(r:ℝ)(v:PairRow p):
    bareOmission j C (fun _=>r) e v=bareOmission j C Prod.snd (e.1,e.2.1,r) v:=by
  funext w
  unfold bareOmission referenceOrdinate
  suffices ph:physicalFit (fun _:FisherState p=>r) e.2.2 0 0 0=
        physicalFit Prod.snd r 0 0 0 by rw [ph]
  funext v;simp [physicalFit,levelOffset,lin,CubeTensorMoments.bil]

theorem lifted_ref_zero {p}(j C:ℝ)(q:FisherState (p+1)→ℝ)(e:Nuisance (p+1))(A:Mat (p+1))
    (v:RawRow (p+1))(dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)(qm:Measurable q)
    (qs:ContDiffAt ℝ 6 q (e.1,e.2.2))(pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C):
    (∫y,rowCoefficient 3 3 (bareOmission j C q e (chosenRow e.1 0 (A.mulVec y) false,v)) ∂Occupancy.gaussianColumn (p+1))=0 ∧
    (∫y,rowCoefficient 3 3 (bareOmission j C q e (v,chosenRow e.1 0 (A.mulVec y) false)) ∂Occupancy.gaussianColumn (p+1))=0:=by
  let Q:=referenceOrdinate j e.1 e.2.1 q e.2.2 C 0 0 0
  have cn:Continuous (fun v:PairRow (p+1)=>paramRows 3 3 Q (0,v)):=by
    apply continuous_iff_continuousAt.mpr;intro v
    have full:=reference_ordinate_regular p 6 (by decide) j e.1 e.2.1 dg det e.2.2 C q 0 0 0 qm
      measurable_const (fun _=>measurable_const) (fun _ _=>measurable_const) qs contDiffAt_const
      (fun _=>contDiffAt_const) (fun _ _=>contDiffAt_const) pos cap v
    have f:ContDiffAt ℝ 0 (paramRows 3 3 Q) (0,v):=param_rows_local 3 3 0 _ full
    exact f.continuousAt.comp (continuous_const.prodMk continuous_id).continuousAt
  have rr:Continuous (fun y:Vec (p+1)=>chosenRow e.1 0 y false):=by
    change Continuous fun y:Vec (p+1)=>(y,e.1,(0:Tensor (p+1) 3),(0:Tensor (p+1) 4))
    exact continuous_id.prodMk continuous_const
  have fc:Continuous (fun y:Vec (p+1)=>rowCoefficient 3 3 (bareOmission j C q e (chosenRow e.1 0 y false,v))):=
    cn.comp (rr.prodMk continuous_const)
  have gc:Continuous (fun y:Vec (p+1)=>rowCoefficient 3 3 (bareOmission j C q e (v,chosenRow e.1 0 y false))):=
    cn.comp (continuous_const.prodMk rr)
  have L:=integrated_reference_cubics j C q e A v dg det qm qs pos cap
  have mf:Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have F:=integral_map (μ:=Occupancy.gaussianColumn (p+1)) mf.aemeasurable fc.aestronglyMeasurable
  have G:=integral_map (μ:=Occupancy.gaussianColumn (p+1)) mf.aemeasurable gc.aestronglyMeasurable
  exact ⟨F.symm.trans L.1,G.symm.trans L.2⟩

theorem native_ref_modes {p}(j C:ℝ)(q:FisherState (p+1)→ℝ)(e:Nuisance (p+1))(A:Mat (p+1))
    (P:RowLaw (p+1))(dg:∀i,e.1 i i=1)(det:0<Matrix.det e.2.1)(qm:Measurable q)
    (qs:ContDiffAt ℝ 6 q (e.1,e.2.2))(pos:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C)
    (b d:Bool)(ref:b=false ∨ d=false)
    (int:Integrable (rankRow33 j C q e A b d) ((rankCoupling P).prod (rankCoupling P))):
    (∫x,rankRow33 j C q e A b d x ∂(rankCoupling P).prod (rankCoupling P))=0:=by
  letI:IsProbabilityMeasure (P:Measure (Vec (p+1))):=P.2
  rcases ref with h|h
  · subst b;rw [integral_prod_symm _ int]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    let f:=fun y=>rowCoefficient 3 3 (bareOmission j C q e (chosenRow e.1 0 (A.mulVec y) false,drawnRow e.1 A z d))
    change (∫u:RankDraw (p+1),f u.2 ∂(P:Measure (Vec (p+1))).prod (Occupancy.gaussianColumn (p+1)))=0
    rw [integral_fun_snd,measureReal_univ_eq_one,one_smul]
    exact (lifted_ref_zero j C q e A _ dg det qm qs pos cap).1
  · subst d;rw [integral_prod _ int]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    let f:=fun y=>rowCoefficient 3 3 (bareOmission j C q e (drawnRow e.1 A z b,chosenRow e.1 0 (A.mulVec y) false))
    change (∫u:RankDraw (p+1),f u.2 ∂(P:Measure (Vec (p+1))).prod (Occupancy.gaussianColumn (p+1)))=0
    rw [integral_fun_snd,measureReal_univ_eq_one,one_smul]
    exact (lifted_ref_zero j C q e A _ dg det qm qs pos cap).2
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_ref_modes
#print axioms SelfNormalized.CubeDensityChart.bare_unseen_row
