import RawSignedIntegration
import RankAnchorIntegrals
import FiniteRankCenter
open MeasureTheory Real Set Filter Finset Matrix
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments CubeDensityChart EmpiricalCube EmpiricalGaussian CubeTensorMoments

/-- Finite omission for a frozen radius is a literal change of scale of the
two physical row amplitudes. This includes its normalized Gaussian density. -/
theorem frozen_ordinate_scale {p}(j z C r:ℝ)(R H:Entries p)(v:PairRow p)
    {c:ℝ}(cp:0<c)(eq:c^2=1-j*z)(w:RowPlane):
    referenceOrdinate j R H Prod.snd r C 0 0 0 (((z,v),w.1),w.2)=
    bareOmission j C Prod.snd (R,H,r) v (w.1/c,w.2/c):=by
  let B:=fun t s u:ℝ=>(((t,v),s),u)
  have scale(i:Fin p):
      (totalMark j R (B z w.1 w.2)).2.1 i i=c^2*(totalMark j R (B 0 (w.1/c) (w.2/c))).2.1 i i:=by
    simp only [B,totalMark,remainderScale,firstRow,secondRow,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_zero,sub_zero,one_mul,←eq]
    field_simp;ring
  have rt(i:Fin p):sqrt ((totalMark j R (B z w.1 w.2)).2.1 i i)=c*sqrt ((totalMark j R (B 0 (w.1/c) (w.2/c))).2.1 i i):=by
    rw [scale,sqrt_mul (sq_nonneg _),sqrt_sq cp.le]
  have q:pathQ j R H (B z w.1 w.2)=pathQ j R H (B 0 (w.1/c) (w.2/c)):=by
    funext i k;unfold pathQ;rw [rt,rt];simp only [B,remainderScale,mul_zero,sub_zero,div_one,←eq];field_simp;ring
  have m:pathMean j R (B z w.1 w.2)=pathMean j R (B 0 (w.1/c) (w.2/c)):=by
    funext i;unfold pathMean;rw [rt]
    simp only [B,firstRow,secondRow]
    rw [show w.1/c*v.1.1 i+w.2/c*v.2.1 i=(w.1*v.1.1 i+w.2*v.2.1 i)/c by ring,div_div, mul_comm c]
  have phy:physicalFit (p:=p) Prod.snd r 0 0 0=fun _=>r:=by
    funext y;simp [physicalFit,levelOffset,lin,CubeTensorMoments.bil]
  change (∫y in fittedRegion (physicalFit Prod.snd r 0 0 0) C (totalMark j R (B z w.1 w.2)),gaussianKernel (pathQ j R H (B z w.1 w.2)) (pathMean j R (B z w.1 w.2)) y)=_
  unfold bareOmission referenceOrdinate;rw [phy,q,m];rfl

theorem finite_frozen_plane {p}(A H:Mat p)(iv:H*(A*A.transpose)=1)(R:Entries p)(dg:∀i,R i i=1)
    (v:PairRow p)(d1:∀i,0≤v.1.2.1 i i)(d2:∀i,0≤v.2.2.1 i i){r C:ℝ}(rp:0<r)(rc:r<C)(j z:ℝ)
    {c:ℝ}(cp:0<c)(eq:c^2=1-j*z):
    (fun w:RowPlane=>referenceOrdinate j R H Prod.snd r C 0 0 0 (((z,v),w.1),w.2))=
    rawRemainingMass A r c v.1.1 (fun i=>v.1.2.1 i i) v.2.1 (fun i=>v.2.2.1 i i):=by
  funext w
  rw [frozen_ordinate_scale j z C r R H v cp eq,←bare_constant_trial j C (R,(H:Entries p),r) r,
      bare_frozen_raw A H iv R dg v d1 d2 rp rc r j,
      raw_remaining_actual A r one_pos _ _ _ _ d1 d2,raw_remaining_actual A r cp _ _ _ _ d1 d2]
  simp

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.finite_frozen_plane
