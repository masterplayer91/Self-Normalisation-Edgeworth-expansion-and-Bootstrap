import PackedNormalLaw
import PackedClassWidth
import ExtendedCubeReference
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube EmpiricalOrdinary EmpiricalReservoir GaussianReference
open PolynomialBandShift (Frame features)
set_option maxHeartbeats 500000

def quadSlot {p k}(F:Frame p k 4)(u:Fin p×Fin p):Fin k:=packedSlot F (by decide:0<2) (by decide) ![u.1,u.2]
def packedScatter {p k}(F:Frame p k 4)(R:Entries p):EV k:=
  (EuclideanSpace.equiv (Fin k) ℝ).symm (fun j=>if hj:j∈range (quadSlot F) then R hj.choose.1 hj.choose.2 else 0)

theorem gram_quad_slot {p k}(F:Frame p k 4)(A:Mat p)(v w:Fin p×Fin p)(hw:quadSlot F v=quadSlot F w):
    (A*A.transpose) v.1 v.2=(A*A.transpose) w.1 w.2:=by
  simp only [Matrix.mul_apply,Matrix.transpose_apply]
  apply sum_congr rfl;intro i _
  let x:Vec p:=fun j=>A j i
  have h:=congrArg (fun z=>features F z x) hw
  simpa [quadSlot,packed_feature,Fin.prod_univ_two,x] using h

theorem packed_scatter_quad {p k}(F:Frame p k 4)(A:Mat p)(v:Fin p×Fin p):
    packedScatter F (A*A.transpose:Entries p) (quadSlot F v)=(A*A.transpose) v.1 v.2:=by
  have hi:quadSlot F v∈Set.range (quadSlot F):=⟨v,rfl⟩
  change (if hj:quadSlot F v∈Set.range (quadSlot F) then _ else 0)=_
  rw [dif_pos hi]
  exact gram_quad_slot F A hi.choose v hi.choose_spec

theorem slot_degree {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(v:Fin m→Fin p):
    PolynomialBandShift.deg (F.ex (packedSlot F mp mb v))=m:=by rw [packed_slot_eq,degree_slots]
theorem packed_scatter_other {p k m}(F:Frame p k 4)(R:Entries p)(mp:0<m)(mb:m≤4)(m2:m≠2)(v:Fin m→Fin p):
    packedScatter F R (packedSlot F mp mb v)=0:=by
  apply dif_neg
  rintro ⟨w,eq⟩
  have h:=congrArg (fun i=>PolynomialBandShift.deg (F.ex i)) eq
  have z:PolynomialBandShift.deg (F.ex (quadSlot F w))=2:=slot_degree ..
  exact m2 ((slot_degree F mp mb v).symm.trans (h.symm.trans z))

theorem packed_scatter_low {p k}(F:Frame p k 4)(R:Entries p):
    lowGet F (packedScatter F R)=0:=by ext i;exact packed_scatter_other F R (by decide:0<1) (by decide) (by decide) _

theorem packed_scatter_smooth {p k}(F:Frame p k 4)(r:ℕ):ContDiff ℝ r (packedScatter F):=by
  let u:=fun R:Entries p=>fun j:Fin k=>if hj:j∈Set.range (quadSlot F) then R hj.choose.1 hj.choose.2 else 0
  have sr:ContDiff ℝ r u:=by
    unfold u;apply contDiff_pi.mpr;intro j
    by_cases h:j∈Set.range (quadSlot F)
    · simp only [dif_pos h];exact (contDiff_apply ℝ ℝ h.choose.2).comp (contDiff_apply ℝ (Vec p) h.choose.1)
    · simp only [dif_neg h];exact contDiff_const
  exact ((EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff).comp sr

theorem packed_anchor_gather {p k}(F:Frame p k 4)(A:Mat p):
    gatherData F (packedScatter F (A*A.transpose))=((0:Vec p),(A*A.transpose:Entries p),0,0):=by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i;exact packed_scatter_other F _ (by decide:0<1) (by decide) (by decide) _
  · funext i j;exact packed_scatter_quad F A (i,j)
  · funext v;exact packed_scatter_other F _ (by decide:0<3) (by decide) (by decide) _
  · funext v;exact packed_scatter_other F _ (by decide:0<4) (by decide) (by decide) _

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.packed_anchor_gather
