import NormalizedBranchShape
open Real Set MeasureTheory Finset Matrix Filter
open scoped BigOperators Classical Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalOrdinary EmpiricalGaussian EmpiricalCube EmpiricalReservoir EmpiricalCalibration GaussianReference BootstrapInterpolation
open PolynomialBandShift (Frame)
set_option maxHeartbeats 600000
set_option maxRecDepth 1500

theorem normalized_branch_meas {p k:ℕ}(F:Frame p k 4)(A:Mat p)(b:Bool):
    Measurable (fun z=>normalizedBranch F A z b):=by
  have mw:Measurable (branchWeight F):=measurable_const.mul (product_envelope_meas _)
  apply measurable_pi_lambda;intro i
  exact ((mw.pow_const _).inv).smul ((measurable_pi_apply i).comp (branchShape_meas F A b))

theorem branch_moment_budget {p k:ℕ}[NeZero p](F:Frame p k 4):
    ∃L K:ℝ,0<L ∧ 0<K ∧ ∀P:RowLaw p,∀{M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    (∀i:ℕ,i≤6→Integrable (fun z=>(branchWeight F z)^i) μ) ∧
    (∫z,(branchWeight F z)^2 ∂μ)≤L ∧ (∫z,(branchWeight F z)^6 ∂μ)≤K*(1+M):=by
  obtain ⟨L,K,lp,kp,cost⟩:=product_sixth_envelope p
  let C:=branchConstant F
  have cp:0<C:=zero_lt_one.trans_le (branch_constant_one F)
  refine ⟨C^2*L,C^6*K,by positivity,by positivity,?_⟩
  intro P M mp std mom μ
  obtain ⟨wi,lo,hi⟩:=cost P mp std mom
  have e(i:ℕ):(fun z=>(branchWeight F z)^i)=fun z=>C^i*(productEnvelope z)^i:=by ext z;unfold branchWeight;rw [mul_pow]
  refine ⟨fun i ir=>by rw [e];exact (wi i ir).const_mul _,?_,?_⟩
  · rw [e,integral_const_mul];exact mul_le_mul_of_nonneg_left lo (sq_nonneg C)
  · rw [e,integral_const_mul,mul_assoc];exact mul_le_mul_of_nonneg_left hi (pow_nonneg cp.le _)

theorem native_amplitude_budget {p k:ℕ}(F:Frame p k 4)(P:RowLaw p)(A:Mat p)(fac:A*A.transpose=correl P)
    (h:ℝ)(b:Bool)(z:Vec p×Vec p):
    let m:=nativePair F P h A
    let T:=normalizedBranch F A z b
    let u:=h*branchWeight F z
    m.u b z=u • T 0 ∧ m.s b z=u^2 • T 1 ∧ m.k b z=u^3 • T 2+u^4 • T 3 ∧
      m.r b z=rowCurve T u:=by
  intro m T u
  have ⟨l,s,c,r⟩:=native_branch_degrees F P A fac h b z
  have E(i:Fin 4):=weighted_shape_degree F A z b i h
  have one:h • branchShape F (A*A.transpose) z.1 (A.mulVec z.2) b 0=u • T 0:=by simpa only [Fin.val_zero,zero_add,pow_one] using E 0
  exact ⟨l.trans one,s.trans (E 1),c.trans (congrArg₂ (·+·) (E 2) (E 3)),r.trans (weighted_branch_curve F A z b h)⟩

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_amplitude_budget
