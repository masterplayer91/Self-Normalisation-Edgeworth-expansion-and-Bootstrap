import RawRetainedJets
open MeasureTheory Finset Real
open scoped BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder EmpiricalCalibration

def rowDir {p}(x s:Vec p)(b:Bool):Params p:=if b then rowV s else rowU x
def rowValue {p}(x s:Vec p)(b:Bool)(j:Fin p):ℝ:=if b then s j else x j
def coordinateDir {p}(b:Bool)(j:Fin p):Params p:=basisDir (if b then .inr j else .inl j)

private theorem coordinates {p}(x s:Vec p)(b:Bool):
    rowDir x s b=∑j,rowValue x s b j •coordinateDir b j:=by
  ext k;cases k with
  | inl k=>cases b <;> simp [rowDir,rowV,rowU,rowValue,coordinateDir,basisDir,Pi.single_apply,Finset.sum_apply,ite_mul,mul_ite]
  | inr k=>cases b <;> simp [rowDir,rowV,rowU,rowValue,coordinateDir,basisDir,Pi.single_apply,Finset.sum_apply,ite_mul,mul_ite]

def directionalValue {p r}(tag:Fin r→Bool)(x s:Vec p)(j:Fin r→Fin p):ℝ:=∏i,rowValue x s (tag i) (j i)
def directionalMark {p r}(tag:Fin r→Bool)(f:Params p→ℝ)(z:Params p)(j:Fin r→Fin p):ℝ:=
    iteratedFDeriv ℝ r f z (fun i=>coordinateDir (tag i) (j i))

/-- In the retained-row Taylor coefficients every projected derivative splits into
the literal Gaussian coordinate derivatives times the original coordinate monomials. -/
theorem directions_expanded {p r}(tag:Fin r→Bool)(f:Params p→ℝ)(z:Params p)(x s:Vec p):
    iteratedFDeriv ℝ r f z (fun i=>rowDir x s (tag i))=
      ∑j:Fin r→Fin p,directionalValue tag x s j*directionalMark tag f z j:=by
  let L:=iteratedFDeriv ℝ r f z
  let G:=fun (i:Fin r)(j:Fin p)=>rowValue x s (tag i) j •coordinateDir (tag i) j
  have sum:L (fun i=>rowDir x s (tag i))=∑j:Fin r→Fin p,L (fun i=>G i (j i)):=by
    simpa only [coordinates,G] using L.toMultilinearMap.map_sum G
  apply sum.trans;apply sum_congr rfl;intro j _
  exact L.map_smul_univ (fun i=>rowValue x s (tag i) (j i)) (fun i=>coordinateDir (tag i) (j i))

theorem integrated_directions {p r Ω}[MeasurableSpace Ω](μ:Measure Ω)(tag:Fin r→Bool)
    (f:Params p→ℝ)(z:Params p)(X S:Ω→Vec p)
    (ints:∀j:Fin r→Fin p,Integrable (fun u=>directionalValue tag (X u) (S u) j) μ):
    (∫u,iteratedFDeriv ℝ r f z (fun i=>rowDir (X u) (S u) (tag i)) ∂μ)=
      ∑j:Fin r→Fin p,(∫u,directionalValue tag (X u) (S u) j ∂μ)*directionalMark tag f z j:=by
  simp_rw [directions_expanded tag]
  rw [integral_finset_sum _ (fun j _=>(ints j).mul_const _)]
  simp only [integral_mul_const]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.integrated_directions
