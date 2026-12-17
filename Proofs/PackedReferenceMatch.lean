import PackedMatchedRows
import PackedNormalLaw
open MeasureTheory ProbabilityTheory Real Set Finset MvPolynomial
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir BootstrapInterpolation EmpiricalCalibration GaussianReference ShiftedInversion
open PolynomialBandShift (Frame features deg)

def referenceScatter {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ):EV k:=
   ∑i,∑j,(correl P i j) • basisTwo F h i j

theorem one_as_injection {p k}(F:Frame p k 4)(h:ℝ)(y:Vec p):
    (∑i,y i • basisOne F h i)=lowPut F (h • y):=by
  ext j
  change (EuclideanSpace.proj (𝕜:=ℝ) j) (∑i,y i • basisOne F h i)=_
  rw [map_sum,lowPut_at]
  apply sum_congr rfl;intro i _
  by_cases e:j=packedLin F i <;> simp [basisOne,EuclideanSpace.single_apply,e,eq_comm,mul_comm]
theorem native_reference_coordinates {p k}(F:Frame p k 4)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(h:ℝ)(x:Vec p×Vec p):
    (nativePair F P h A).r false x=lowPut F (h • A.mulVec x.2)+referenceScatter F P h:=by
  let μ:=(P:Measure (Vec p));letI:IsProbabilityMeasure μ:=P.2
  have cov(i j:Fin p):(∫w:Vec p×Vec p,w.1 i*w.1 j ∂μ.prod (Occupancy.gaussianColumn p))=correl P i j:=by
    change (∫w:Vec p×Vec p,(fun y:Vec p=>y i*y j) w.1 ∂μ.prod (Occupancy.gaussianColumn p))=_
    rw [integral_fun_fst (fun y:Vec p=>y i*y j)];simp [correl,μ]
  have eq:(fun i=>gaussLin (A i) x.2)=A.mulVec x.2:=by ext i;simp [gaussLin,Occupancy.aff,Matrix.mulVec,dotProduct]
  change ((∑i,gaussLin (A i) x.2 • basisOne F h i)+(∑i,∑j,(∫w:Vec p×Vec p,w.1 i*w.1 j ∂μ.prod (Occupancy.gaussianColumn p)) • basisTwo F h i j))+0=_
  simp only [add_zero,cov]
  have u:=one_as_injection F h (fun i=>gaussLin (A i) x.2)
  rw [eq] at u
  simpa only [←eq,referenceScatter] using congrArg (fun v=>v+referenceScatter F P h) u

theorem part_measurable {p k}(F:Frame p k 4)(d:ℕ)(h:ℝ):Measurable (part F d h):=by
  apply (EuclideanSpace.measurableEquiv (Fin k)).symm.measurable.comp (measurable_pi_lambda _ _)
  intro j
  change Measurable (fun x:Vec p=>if deg (F.ex j)=d then h^d*features F j x else 0)
  by_cases e:deg (F.ex j)=d
  · simp only [e,if_true];exact measurable_const.mul (meas_feature F j)
  · simp only [e,if_false];exact measurable_const

theorem native_measurable {p k}(F:Frame p k 4)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(h:ℝ):
    MeasMarks (nativePair F P h A):=by
  constructor
  · intro b;cases b
    · change Measurable (fun x:Vec p×Vec p=>∑i,gaussLin (A i) x.2 • basisOne F h i)
      unfold gaussLin Occupancy.aff;fun_prop
    · change Measurable (fun x:Vec p×Vec p=>∑i,x.1 i • basisOne F h i)
      fun_prop
  · intro b;cases b <;> simp only [nativePair,liftedPair,Bool.false_eq_true,if_false,if_true] <;> fun_prop
  · intro b;cases b
    · exact measurable_const
    · exact ((part_measurable F 3 h).add (part_measurable F 4 h)).comp measurable_fst

theorem native_law_maps {p k}(F:Frame p k 4)(P:RowLaw p)(std:standardRows P){κ K:ℝ}
    (kp:0≤κ)(sp:spectralBounds P κ K)(h:ℝ):
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    ∃A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P ∧
    MatchedPrimitives μ (nativePair F P h A) ∧
    μ.map ((nativePair F P h A).r true)=packedLaw F P h ∧
    μ.map ((nativePair F P h A).r false)=projectedNormal F h A (referenceScatter F P h):=by
  intro μ
  obtain ⟨A,fac,mat,obj⟩:=native_match F P std kp sp h
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have zm:Measurable (fun y:Vec p=>h • A.mulVec y):=by unfold Matrix.mulVec dotProduct;fun_prop
  have im:Measurable (fun y=>lowPut F y+referenceScatter F P h):=(lowPut F).continuous.measurable.add measurable_const
  refine ⟨A,fac,mat,?_,?_⟩
  · rw [show (nativePair F P h A).r true=physicalLift F h ∘ Prod.fst by funext x;exact obj x]
    rw [←Measure.map_map (physicalLift_meas F h) measurable_fst]
    change (((P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)).map Prod.fst).map _=_
    simp [packedLaw]
  · rw [show (nativePair F P h A).r false=(fun y=>lowPut F (h • A.mulVec y)+referenceScatter F P h) ∘ Prod.snd by funext x;exact native_reference_coordinates ..]
    change μ.map (((fun y=>lowPut F y+referenceScatter F P h) ∘ (fun y=>h • A.mulVec y)) ∘ Prod.snd)=_
    rw [←Measure.map_map (im.comp zm) measurable_snd]
    change (((P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)).map Prod.snd).map _=_
    simp only [Measure.map_snd_prod,measure_univ,one_smul,projectedNormal]
    rw [Measure.map_map im zm];rfl

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_law_maps
