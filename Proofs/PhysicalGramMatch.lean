import PackedReferenceMatch
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir BootstrapInterpolation EmpiricalCalibration GaussianReference
open PolynomialBandShift (Frame)

theorem native_match_given {p k:ℕ}(F:Frame p k 4)(P:RowLaw p)(std:standardRows P)(h:ℝ)(A:Matrix (Fin p) (Fin p) ℝ)
    (fac:A*A.transpose=correl P):
    MatchedPrimitives ((P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)) (nativePair F P h A):=by

  let γ:=Occupancy.gaussianColumn p
  let ν:Measure (Vec p):=P
  haveI : IsProbabilityMeasure ν := P.2
  have lp (i:Fin p) : MemLp (fun x:Vec p=>x i) 2 ν := by
    apply (memLp_two_iff_integrable_sq (measurable_pi_apply i).aestronglyMeasurable).2
    apply Integrable.of_integral_ne_zero
    have h: (∫ x:Vec p,x i*x i ∂ν)=1 := (std i).2
    simpa only [pow_two,h] using (one_ne_zero : (1:ℝ)≠0)
  have first : MeasurePreserving Prod.fst (ν.prod γ) ν := ⟨measurable_fst,by simp [γ]⟩
  have second : MeasurePreserving Prod.snd (ν.prod γ) γ := ⟨measurable_snd,by simp [ν]⟩
  have fstInt {f:Vec p→ℝ} (h:Integrable f ν) := (first.integrable_comp h.aestronglyMeasurable).2 h
  have sndInt {f:Vec p→ℝ} (h:Integrable f γ) := (second.integrable_comp h.aestronglyMeasurable).2 h
  apply matched_lifted_pair
  · intro i; exact fstInt ((lp i).integrable (by norm_num))
  · intro i; exact sndInt (gaussian_linear_moments (A i) (A i)).1
  · intro i j; exact fstInt ((lp i).integrable_mul (lp j))
  · intro i j; exact sndInt (gaussian_linear_moments (A i) (A j)).2.1
  · intro i
    rw [integral_fun_fst (fun x:Vec p=>x i),integral_fun_snd (gaussLin (A i))]
    simp only [measureReal_univ_eq_one,one_smul]
    exact (std i).1.trans (gaussian_linear_moments (A i) (A i)).2.2.1.symm
  · intro i j
    rw [integral_fun_fst (fun x:Vec p=>x i*x j),integral_fun_snd (fun z=>gaussLin (A i) z*gaussLin (A j) z)]
    simp only [measureReal_univ_eq_one,one_smul]
    rw [(gaussian_linear_moments (A i) (A j)).2.2.2]
    exact (congrFun (congrFun fac i) j).symm


theorem native_true_eq {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ)(A:Matrix (Fin p) (Fin p) ℝ)(x:Vec p×Vec p):
    (nativePair F P h A).r true x=physicalLift F h x.1:=by
  change (∑i,x.1 i • basisOne F h i)+(∑i,∑j,(x.1 i*x.1 j) • basisTwo F h i j)+(part F 3 h x.1+part F 4 h x.1)=_
  rw [basis_one_coordinates,basis_two_coordinates,physical_sum_parts];abel

theorem native_maps_given {p k}(F:Frame p k 4)(P:RowLaw p)(std:standardRows P)(h:ℝ)(A:Matrix (Fin p) (Fin p) ℝ)
    (fac:A*A.transpose=correl P):
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    MatchedPrimitives μ (nativePair F P h A) ∧
    μ.map ((nativePair F P h A).r true)=packedLaw F P h ∧
    μ.map ((nativePair F P h A).r false)=projectedNormal F h A (referenceScatter F P h):=by
  intro μ
  have obj:=native_true_eq F P h A
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have zm:Measurable (fun y:Vec p=>h • A.mulVec y):=by unfold Matrix.mulVec dotProduct;fun_prop
  have im:Measurable (fun y=>lowPut F y+referenceScatter F P h):=(lowPut F).continuous.measurable.add measurable_const
  refine ⟨native_match_given F P std h A fac,?_,?_⟩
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
#print axioms SelfNormalized.CubeDensityChart.native_maps_given
