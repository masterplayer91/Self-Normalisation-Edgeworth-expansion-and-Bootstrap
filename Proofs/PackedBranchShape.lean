import RetainedChartJets
import UniformRowAmplitude
import PackedAnchorLocalization
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalReservoir EmpiricalCalibration GaussianReference
open PolynomialBandShift (Frame)
set_option maxHeartbeats 650000
set_option maxRecDepth 1500

def branchShape {p k}(F:Frame p k 4)(R:Entries p)(x s:Vec p)(b:Bool):RowShape (EV k):=
  if b then fun d=>part F (d.val+1) 1 x else ![lowPut F s,packedScatter F R,0,0]

theorem part_unit {p k}(F:Frame p k 4)(d:ℕ)(t:ℝ)(x:Vec p):part F d t x=t^d • part F d 1 x:=by
  ext j
  change (if PolynomialBandShift.deg (F.ex j)=d then t^d*PolynomialBandShift.features F j x else 0)=
    t^d*(if PolynomialBandShift.deg (F.ex j)=d then 1^d*PolynomialBandShift.features F j x else 0)
  split <;> simp

theorem packed_branch_curve {p k}(F:Frame p k 4)(R:Entries p)(x s:Vec p)(b:Bool)(t:ℝ):
    packedBranch F R t x s b=rowCurve (branchShape F R x s b) t:=by
  cases b
  · simp [packedBranch,rowCurve,branchShape,Fin.sum_univ_four]
  · simp [packedBranch,rowCurve,branchShape,Fin.sum_univ_four,physical_sum_parts,part_unit F _ t x,add_assoc];rfl

theorem branchShape_meas {p k:ℕ}(F:Frame p k 4)(A:Mat p)(b:Bool):
    Measurable (fun z:Vec p×Vec p=>branchShape F (A*A.transpose) z.1 (A.mulVec z.2) b):=by
  cases b
  · apply measurable_pi_lambda;intro j;fin_cases j <;> simp only [branchShape,Bool.false_eq_true,if_false,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three] <;>
      first | exact measurable_const | exact (lowPut F).continuous.measurable.comp ((show Measurable A.mulVec by unfold Matrix.mulVec dotProduct;fun_prop).comp measurable_snd)
  · exact measurable_pi_lambda _ (fun d=>(part_measurable F (d.val+1) 1).comp measurable_fst)

theorem native_branch_degrees {p k:ℕ}(F:Frame p k 4)(P:RowLaw p)(A:Mat p)(fac:A*A.transpose=correl P)
    (h:ℝ)(b:Bool)(z:Vec p×Vec p):
    let m:=nativePair F P h A
    let T:=branchShape F (A*A.transpose) z.1 (A.mulVec z.2) b
    m.u b z=h • T 0 ∧ m.s b z=h^2 • T 1 ∧ m.k b z=h^3 • T 2+h^4 • T 3 ∧
      m.r b z=packedBranch F (A*A.transpose) h z.1 (A.mulVec z.2) b:=by
  intro m T
  cases b
  · have lin:m.u false z=lowPut F (h • A.mulVec z.2):=by
      change ∑i,gaussLin (A i) z.2 • basisOne F h i=_
      simpa [gaussLin,Occupancy.aff,Matrix.mulVec,dotProduct] using one_as_injection F h (A.mulVec z.2)
    have rt:=native_reference_coordinates F P A h z
    rw [reference_scatter_eq F P A h fac] at rt
    have sc:m.s false z=h^2 • packedScatter F (A*A.transpose):=by
      change m.u false z+m.s false z+0=_ at rt
      rw [add_zero,lin] at rt;exact add_left_cancel rt
    refine ⟨?_,sc,?_,rt⟩
    · rw [lin,map_smul];rfl
    · change (0:EV k)=h^3 • (0:EV k)+h^4 • (0:EV k);simp
  · refine ⟨?_,?_,?_,native_true_eq F P h A z⟩
    · change (∑i,z.1 i • basisOne F h i)=h • part F 1 1 z.1
      rw [basis_one_coordinates,part_unit F 1 h,pow_one]
    · change (∑i,∑j,(z.1 i*z.1 j) • basisTwo F h i j)=h^2 • part F 2 1 z.1
      rw [basis_two_coordinates,part_unit F 2 h]
    · change part F 3 h z.1+part F 4 h z.1=_
      rw [part_unit F 3 h,part_unit F 4 h];rfl

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_branch_degrees
