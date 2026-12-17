import ReferenceRowRemoval
import RawOmittedGaussian
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalPrepivot
set_option maxHeartbeats 850000

/-- A frozen-radius specialization of the moving-scatter reference ordinate
is exactly the raw omitted Gaussian probability. The common remaining
Gaussian is normalized at zero omission. This is a pointwise identity. -/
theorem bare_frozen_raw {p}(A H:Mat p)(iv:H*(A*A.transpose)=1)(R:Entries p)(dg:∀i,R i i=1)
    (v:PairRow p)(d1:∀i,0≤v.1.2.1 i i)(d2:∀i,0≤v.2.2.1 i i){r C:ℝ}(rp:0<r)(rc:r<C)(a j:ℝ):
    bareOmission j C (fun _=>r) (R,H,a) v=
    rawRemainingMass A r 1 v.1.1 (fun i=>v.1.2.1 i i) v.2.1 (fun i=>v.2.2.1 i i):=by
  funext w
  let W:PathDomain p:=(((0,v),w.1),w.2)
  let T:=totalMark j R W
  have re:min C (rawRadius (fun _=>r) a 0 0 T.2.1 T.2.2.1 T.2.2.2)=r:=min_eq_right rc.le
  have pos(i:Fin p):0<pathScatter R v.1.2.1 v.2.2.1 w i i:=by
    simp only [pathScatter,dg];have:=d1 i;have:=d2 i;positivity
  have est:=zero_ordinate_eq j R (H:Entries p) (fun _=>r) a C 0 0 0 v w
    (show 0<min C (rawRadius (fun _=>r) a 0 0 T.2.1 T.2.2.1 T.2.2.2) by rw [re];exact rp)
  have P:=path_at_zero j R (H:Entries p) v w
  change referenceOrdinate j R (H:Entries p) (fun _=>r) a C 0 0 0 W=_
  rw [est,re,P.2.1,P.2.2,←physical_gaussian_probability A H iv R v.1.2.1 v.2.2.1 v.1.1 v.2.1 w pos rp]
  unfold rawRemainingMass
  congr 2
  ext z
  simp only [mem_setOf_eq,one_mul,one_pow]
  rw [pi_norm_le_iff_of_nonneg rp.le]
  apply forall_congr';intro i
  simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (sqrt_nonneg _),pathScatter,dg]
  apply div_le_iff₀;apply sqrt_pos.mpr;simpa [pathScatter,dg] using pos i

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.bare_frozen_raw
