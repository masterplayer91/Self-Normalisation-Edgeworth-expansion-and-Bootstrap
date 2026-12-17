import RawFrozenOmission
import SixthPhysicalRank
open MeasureTheory Real Set Filter Finset Matrix
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments CubeDensityChart EmpiricalCube EmpiricalGaussian CubeTensorMoments
set_option maxHeartbeats 800000

def frozenCenter {p}(P:RowLaw p)(A H:Mat p)(r C z t:ℝ):ℝ:=
  finiteRankCenter (fun j=>referenceOrdinate j (correl P) (H:Entries p) Prod.snd r C 0 0 0)
    (rankCoupling P) Prod.fst (fun w=>A.mulVec w.2) (correl P) z t

private theorem draw_coords {p}(R:Entries p)(A:Mat p)(x:RankDraw p)(b:Bool)(dg:∀i,R i i=1):
    (drawnRow R A x b).1=retainedX A b x ∧ (fun i=>(drawnRow R A x b).2.1 i i)=retainedS b x:=by
  cases b <;> simp [drawnRow,chosenRow,retainedX,retainedS,lowerScatter,dg,pow_two] <;> rfl

theorem actual_frozen_center {p}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 6 M)
    (A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){r C:ℝ}(rp:0<r)(cap:r<C)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(std:standardRows P)(sp:spectralBounds P κ K)(fac:A*A.transpose=correl P)
    (z t:ℝ){u v:ℝ}(up:0<u)(vp:0<v)(us:u^2=1-z)(vs:v^2=1-2*z):
    frozenCenter P A H r C z t = radiusCDF A r+z*u⁻¹^4*single4 P A r+t*v⁻¹^6*paired33 P A r:=by
  let R:=correl P;let μ:=rankCoupling P
  let D:=fun (j:ℕ)=>referenceOrdinate (j:ℝ) R (H:Entries p) Prod.snd r C 0 0 0
  have dg(i):R i i=1:=(std i).2
  have pos(b:Bool)(w:RankDraw p)(i:Fin p):0≤retainedS b w i:=by cases b <;> simp [retainedS,sq_nonneg]
  have cp(b:Bool)(w:RankDraw p):paramRows 4 0 (D 1) (z,drawnRow R A w b,chosenRow R 0 0 false)=rowCoefficient 4 0 (singlePlane A r u b w):=by
    let row:=drawnRow R A w b
    let B:PairRow p:=(row,chosenRow R 0 0 false)
    have d1:=draw_coords R A w b dg
    have sc(i):0≤row.2.1 i i:=by simpa only [←d1.2] using pos b w i
    have od(i):0≤B.2.2.1 i i:=by simp [B,chosenRow,lowerScatter,dg]
    have e:=finite_frozen_plane A H iv R dg B sc od rp cap 1 z up (by simpa using us)
    simp only [D,Nat.cast_one,paramRows]
    change rowCoefficient 4 0 (fun y:RowPlane=>referenceOrdinate 1 R H Prod.snd r C 0 0 0 (((z,B),y.1),y.2))=_
    rw [e]
    unfold rowCoefficient partialY singlePlane
    simp only [iteratedDeriv_zero,B,row,d1.1,d1.2]
    simp [rawRemainingMass]
  have pp(b d:Bool)(w:RankDraw p×RankDraw p):paramRows 3 3 (D 2) (z,drawnRow R A w.1 b,drawnRow R A w.2 d)=rowCoefficient 3 3 (pairedPlane A r v b d w):=by
    let B:PairRow p:=(drawnRow R A w.1 b,drawnRow R A w.2 d)
    have l:=draw_coords R A w.1 b dg;have rr:=draw_coords R A w.2 d dg
    have e:=finite_frozen_plane A H iv R dg B (fun i=>by simpa only [←l.2] using pos b w.1 i) (fun i=>by simpa only [←rr.2] using pos d w.2 i) rp cap 2 z vp vs
    change rowCoefficient 3 3 (fun y:RowPlane=>referenceOrdinate 2 R H Prod.snd r C 0 0 0 (((z,B),y.1),y.2))=_
    rw [e];simp only [B,l.1,l.2,rr.1,rr.2,pairedPlane]
  have zero:D 0 (((z,0),0),0)=radiusCDF A r:=by
    have e:=congrFun (finite_frozen_plane A H iv R dg (0:PairRow p) (by simp) (by simp) rp cap 0 z one_pos (by simp)) (0:RowPlane)
    rw [raw_remaining_actual A r one_pos _ _ _ _ (by simp) (by simp)] at e
    have src:rowSource (0:Vec p) (fun _=>0) 0 (fun _=>0) ((0:RowPlane).1/1,(0:RowPlane).2/1)=0:=by funext i;cases i <;> simp [rowSource]
    simpa only [D,Nat.cast_zero] using e.trans ((congrArg (gaussianBoundary A (cube r)) src).trans (radius_boundary A r))
  have i1:=(native_price_integrable P mom A H iv dh rp up).1
  have i2:=(native_price_integrable P mom A H iv dh rp vp).2
  have mo4:=Manuscript.marginalMomentLower P (by norm_num) (by norm_num:(4:ℝ)≤6) mom
  have canon:=retained_canonical_prices P mom mo4 A H iv dh rp kp Kp std sp fac
  let s:=fun b w=>rowCoefficient 4 0 (singlePlane A r u b w)
  let d:=fun b e w=>rowCoefficient 3 3 (pairedPlane A r v b e w)
  have single(w:RankDraw p):fourthRemainder (D 1) R 0 z w.1 (A.mulVec w.2)=s true w-s false w:=by
    simp only [fourthRemainder,lin,Pi.zero_apply,zero_mul,Finset.sum_const_zero,sub_zero]
    exact congrArg₂ (·-·) (cp true w) (cp false w)
  have pair(w:RankDraw p×RankDraw p):pairedRemainder (D 2) R 0 z w.1.1 w.2.1 (A.mulVec w.1.2) (A.mulVec w.2.2)=d true true w-d false true w-d true false w+d false false w:=by
    simp only [pairedRemainder,CubeTensorMoments.bil,Pi.zero_apply,zero_mul,Finset.sum_const_zero,add_zero,sub_zero]
    exact congrArg₂ (·+·) (congrArg₂ (·-·) (congrArg₂ (·-·) (pp true true w) (pp false true w)) (pp true false w)) (pp false false w)
  change D 0 (((z,0),0),0)+z*(∫w,fourthRemainder (D 1) R 0 z w.1 (A.mulVec w.2) ∂μ)+
    t*(∫w,pairedRemainder (D 2) R 0 z w.1.1 w.2.1 (A.mulVec w.1.2) (A.mulVec w.2.2) ∂μ.prod μ)=_
  simp_rw [zero,single,pair]
  have I(b):Integrable (s b) μ:=i1 b
  have J(b c):Integrable (d b c) (μ.prod μ):=i2 b c
  have k:Integrable (fun w=>d true true w-d false true w) (μ.prod μ):=(J true true).sub (J false true)
  have l:Integrable (fun w=>d true true w-d false true w-d true false w) (μ.prod μ):=k.sub (J true false)
  rw [integral_sub (I true) (I false),integral_add l (J false false),integral_sub k (J true false),integral_sub (J true true) (J false true)]
  unfold s d μ rankCoupling
  rw [(canon.2 u up).1,(canon.2 v vp).2 true true,(canon.2 v vp).2 false true,(canon.2 v vp).2 true false,(canon.2 v vp).2 false false];simp;ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.actual_frozen_center
