import ActualFittedQuadraticGap
import Mathlib.LinearAlgebra.Matrix.PosDef
open MeasureTheory ProbabilityTheory Real Finset Set Matrix
open scoped BigOperators Matrix RealInnerProductSpace ComplexOrder
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion
open ProjectedSandwich (factorLaw)
private theorem mat_meas {p k:ℕ}(M:Matrix (Fin k) (Fin p) ℝ):Measurable M.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop

private theorem pushed_cf {p k:ℕ}(M:Matrix (Fin k) (Fin p) ℝ)(t:EuclideanSpace ℝ (Fin k)):
    let e:=EuclideanSpace.measurableEquiv (Fin k)
    charFun (((freq p).map M.mulVec).map e.symm) t=
        (Real.exp (-(dotProduct (fun i=>t i) ((M*M.transpose).mulVec (fun i=>t i)))/2):ℂ):=by
  intro e
  let v:V k:=fun i=>t i
  let y:=M.transpose.mulVec v
  have line(z:V p):⟪e.symm (M.mulVec z),t⟫=dot y z:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change v ⬝ᵥ (M*ᵥz)=_
    rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose];rfl
  have quad:dot y y=dotProduct v ((M*M.transpose).mulVec v):=by
    change (M.transpose.mulVec v) ⬝ᵥ (M.transpose.mulVec v)=_
    rw [←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
    simp only [Matrix.transpose_transpose];exact dotProduct_comm _ _
  rw [charFun_apply,Measure.map_map e.symm.measurable (mat_meas M),integral_map (e.symm.measurable.comp (mat_meas M)).aemeasurable
    (show Continuous (fun z:EuclideanSpace ℝ (Fin k)=>Complex.exp (((⟪z,t⟫:ℝ):ℂ)*Complex.I)) by fun_prop).measurable.aestronglyMeasurable]
  change (∫x:V p,Complex.exp (((⟪e.symm (M.mulVec x),t⟫:ℝ):ℂ)*Complex.I) ∂freq p)=_
  simp_rw [line]
  have g:=gaussian_kernel_fourier y
  change (∫x:V p,Complex.exp (((dot y x:ℝ):ℂ)*Complex.I) ∂freq p)=(Real.exp (-dot y y/2):ℂ) at g
  rw [g,quad]

theorem rect_factor_compression {p k:ℕ}(M:Matrix (Fin k) (Fin p) ℝ):
    ∃B:Matrix (Fin k) (Fin k) ℝ,B*B.transpose=M*M.transpose ∧ (freq p).map M.mulVec=factorLaw B:=by
  classical
  have ps:Matrix.PosSemidef (M*M.transpose):=by simpa using Matrix.posSemidef_self_mul_conjTranspose M
  obtain ⟨C,eq⟩:=Matrix.posSemidef_iff_eq_transpose_mul_self.mp ps
  let B:=C.transpose
  have gram:B*B.transpose=M*M.transpose:=by simpa [B] using eq.symm
  refine ⟨B,gram,?_⟩
  let e:=EuclideanSpace.measurableEquiv (Fin k)
  haveI:IsProbabilityMeasure ((freq p).map M.mulVec):=isProbabilityMeasure_map (mat_meas M).aemeasurable
  haveI:IsProbabilityMeasure (((freq p).map M.mulVec).map e.symm):=isProbabilityMeasure_map e.symm.measurable.aemeasurable
  haveI:IsProbabilityMeasure ((factorLaw B).map e.symm):=isProbabilityMeasure_map e.symm.measurable.aemeasurable
  have E:((freq p).map M.mulVec).map e.symm=(factorLaw B).map e.symm:=by
    apply Measure.ext_of_charFun;funext t
    rw [pushed_cf,show factorLaw B=(freq k).map B.mulVec by rfl,pushed_cf,gram]
  have D:=congrArg (Measure.map e) E
  simp only [Measure.map_map e.measurable e.symm.measurable,MeasurableEquiv.self_comp_symm,Measure.map_id] at D
  exact D

/-- The Gaussian target of each lower-dimensional signed subface is the
genuine projected Gaussian law with its own square covariance factor. -/
theorem signed_gaussian_subface {p k:ℕ}(A:Matrix (Fin p) (Fin p) ℝ)(ι:Fin k↪Fin p)(e:V k):
    ∃B:Matrix (Fin k) (Fin k) ℝ,
      (∀i j,(B*B.transpose) i j=e i*e j*((A*A.transpose) (ι i) (ι j))) ∧
      (factorLaw A).map (fun x i=>e i*x (ι i))=factorLaw B:=by
  let M:Matrix (Fin k) (Fin p) ℝ:=Matrix.of (fun i l=>e i*A (ι i) l)
  obtain ⟨B,gram,law⟩:=rect_factor_compression M
  refine ⟨B,?_,?_⟩
  · intro i j;rw [gram];simp only [M,Matrix.mul_apply,Matrix.of_apply,Matrix.transpose_apply,Finset.mul_sum]
    apply sum_congr rfl;intro l _;ring
  · rw [factorLaw,Measure.map_map (by fun_prop:Measurable (fun (x:V p)(i:Fin k)=>e i*x (ι i))) (mat_meas A)]
    have eq:(fun (x:V p)(i:Fin k)=>e i*x (ι i)) ∘ A.mulVec=M.mulVec:=by
      funext x i;simp [M,Matrix.mulVec,dotProduct,Finset.mul_sum,mul_assoc]
    rw [eq];exact law

end SelfNormalized.EmpiricalCube
#print axioms SelfNormalized.EmpiricalCube.signed_gaussian_subface
