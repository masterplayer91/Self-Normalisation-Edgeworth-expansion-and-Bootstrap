import GaussianPackedProbability
import QuarticObservedSubfaces
open MeasureTheory Real Set Finset Function
open scoped NNReal BigOperators ContDiff Classical
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification EmpiricalThird EmpiricalOrdinary ShiftedInversion SignedProjection
open CubeDensityChart BootstrapInterpolation EmpiricalReservoir
open PolynomialBandShift (Frame)

def lowGet {p k}(F:Frame p k 4):EV k→L[ℝ]Vec p:=
    ContinuousLinearMap.pi (fun i=>EuclideanSpace.proj (𝕜:=ℝ) (packedLin F i))
def lowPut {p k}(F:Frame p k 4):Vec p→L[ℝ]EV k:=
    ∑i:Fin p,(ContinuousLinearMap.proj i : Vec p→L[ℝ]ℝ).smulRight (EuclideanSpace.single (packedLin F i) 1)

theorem get_eq {p k}(F:Frame p k 4)(z:EV k):lowGet F z=faceCoordinates F z:=rfl
theorem lowPut_at {p k}(F:Frame p k 4)(y:Vec p)(j:Fin k):
    lowPut F y j=∑i:Fin p,if j=packedLin F i then y i else 0:=by
  classical
  change (EuclideanSpace.proj (𝕜:=ℝ) j) ((∑i:Fin p,(ContinuousLinearMap.proj i : Vec p→L[ℝ]ℝ).smulRight (EuclideanSpace.single (packedLin F i) 1)) y)=_
  simp [ContinuousLinearMap.sum_apply,EuclideanSpace.single_apply,apply_ite,PiLp.smul_apply]
theorem lowGet_put {p k}(F:Frame p k 4)(y:Vec p):lowGet F (lowPut F y)=y:=by
  ext j;change lowPut F y (packedLin F j)=_;rw [lowPut_at];simp [(packed_injective F).eq_iff]
theorem get_norm {p k}(F:Frame p k 4):‖lowGet F‖≤1:=by
  apply (lowGet F).opNorm_le_bound zero_le_one;intro x
  rw [one_mul];apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro j;exact PiLp.norm_apply_le x (packedLin F j)
theorem lowPut_displacement {p k}(F:Frame p k 4)(s:Fin p→Fin 3)(w:Vec p):
    lowPut F (lowGet F (packedDisplacement F s w))=packedDisplacement F s w:=by
  ext i;rw [lowPut_at]
  change (∑j:Fin p,if i=packedLin F j then packedDisplacement F s w (packedLin F j) else 0)=_
  simp only [displacement_eq];change _=∑j:Fin p,if packedLin F j=i then _ else 0
  congr 1;ext j;by_cases e:i=packedLin F j <;> simp [e,eq_comm]
def highRest {p k}(F:Frame p k 4):EV k→L[ℝ]EV k:=diagMap (fun i=>if i∈Set.range (packedLin F) then 0 else 1)
theorem highRest_norm {p k}(F:Frame p k 4):‖highRest F‖≤1:=by apply diagMap_norm;intro i;split <;>norm_num
theorem split_packed {p k}(F:Frame p k 4)(x:EV k):lowPut F (lowGet F x)+highRest F x=x:=by
  ext i;change lowPut F (lowGet F x) i+(if i∈Set.range (packedLin F) then 0 else 1)*x i=x i
  by_cases hi:i∈Set.range (packedLin F)
  · rcases hi with ⟨j,rfl⟩
    have a:=congrFun (lowGet_put F (lowGet F x)) j
    change lowPut F (lowGet F x) (packedLin F j)=x (packedLin F j) at a
    simp [a,Set.mem_range_self]
  · have z:lowPut F (lowGet F x) i=0:=by rw [lowPut_at];apply sum_eq_zero;intro j _;rw [if_neg];intro ij;exact hi ⟨j,ij.symm⟩
    simp [hi,z]

theorem fitPut {p k}(F:Frame p k 4)(h:ℝ)(y:Vec p):
    qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h (lowPut F y)=h • lowPut F y:=by
  ext i
  change (if PolynomialBandShift.deg (F.ex i)=1 then h else 1)*lowPut F y i=h*lowPut F y i
  by_cases d:PolynomialBandShift.deg (F.ex i)=1
  · rw [if_pos d]
  · have z:lowPut F y i=0:=by
      rw [lowPut_at];apply sum_eq_zero;intro j _;rw [if_neg];intro e;exact d (e ▸ (packed_linear_degree F j))
    simp [z]
theorem fit_norm {p k}(F:Frame p k 4)(h:ℝ)(hh:|h|≤1):
    ‖qfitLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h‖≤1:=by
  apply diagMap_norm;intro i;split
  · exact hh
  · norm_num

def projectedNormal {p k}(F:Frame p k 4)(z:ℝ)(V:Mat p)(v:EV k):Measure (EV k):=
   ((freq p).map (fun y=>z • V.mulVec y)).map (fun x=>lowPut F x+v)
private theorem pm {p:ℕ}(V:Mat p)(z:ℝ):Measurable (fun y=>z • V.mulVec y):=by
  exact (show Measurable V.mulVec by unfold Matrix.mulVec dotProduct;fun_prop).const_smul z
instance projectedNormal_prob {p k}(F:Frame p k 4)(z:ℝ)(V:Mat p)(v:EV k):IsProbabilityMeasure (projectedNormal F z V v):=by
  haveI:IsProbabilityMeasure ((freq p).map (fun y=>z • V.mulVec y)):=isProbabilityMeasure_map (pm V z).aemeasurable
  apply isProbabilityMeasure_map ((lowPut F).continuous.measurable.add measurable_const).aemeasurable

theorem packed_normal_exact {p k}(F:Frame p k 4)(m:ℕ)(z:ℝ)(mz:(m:ℝ)*z^2=1)(V:Mat p)(v:EV k)
    (W:Set (EV k))(me:MeasurableSet W)(s:EV k):
    ((step (projectedNormal F z V v))^[m] (indicatorTest W me)).value s=
      (ProjectedSandwich.factorLaw V).real {y|s+(lowPut F y+m • v)∈W}:=by
  let Q:=(freq p).map (fun y=>z • V.mulVec y)
  letI:IsProbabilityMeasure Q:=isProbabilityMeasure_map (pm V z).aemeasurable
  let map:=fun x=>lowPut F x+v
  have mm:Measurable map:=(lowPut F).continuous.measurable.add measurable_const
  let f:=fun y:Fin m→Vec p=>fun i=>map (y i)
  have mp:MeasurePreserving f (Measure.pi (fun _:Fin m=>Q)) (Measure.pi (fun _:Fin m=>projectedNormal F z V v)):=by
    apply measurePreserving_pi;intro i;exact ⟨mm,rfl⟩
  let S:Set (Fin m→EV k):={x|s+∑i,x i∈W}
  have sm:MeasurableSet S:=me.preimage (by fun_prop)
  let T:Set (Vec p):={y|s+(lowPut F y+m • v)∈W}
  have tm:MeasurableSet T:=me.preimage (by fun_prop)
  have se:f ⁻¹'S=(fun y:Fin m→Vec p=>∑i,y i) ⁻¹'T:=by
    ext y
    change s+∑i:Fin m,(lowPut F (y i)+v)∈W ↔ s+(lowPut F (∑i,y i)+m • v)∈W
    simp [Finset.sum_add_distrib]
  have mass:=congrArg ENNReal.toReal (mp.measure_preimage sm.nullMeasurableSet)
  rw [iid_event,←gaussian_sums_exact V m z mz]
  change _=(sums Q m).real T
  rw [sums,map_measureReal_apply (by fun_prop) tm,←se];exact mass.symm
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.packed_normal_exact
