import PackedQuarticGeometry
import QuarticPhysicalChart
import DistinctCubicFace
open Real MeasureTheory Finset MvPolynomial
open scoped BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir EmpiricalCube CubeTensorMoments
open PolynomialBandShift (Frame features)
def powerSlots {p m}(j:Fin m→Fin p):PolynomialBandShift.E p:=∑t,Finsupp.single (j t) 1
theorem degree_slots {p m}(j:Fin m→Fin p):PolynomialBandShift.deg (powerSlots j)=m:=by
  have a:PolynomialBandShift.deg (powerSlots j)=∑i,(powerSlots j) i:=Finsupp.sum_fintype _ _ (fun _=>rfl)
  rw [a];simp only [powerSlots,Finsupp.finset_sum_apply];rw [sum_comm];simp [Finsupp.single_apply]
theorem degree_pos_frame {p k d}(F:Frame p k d)(i:Fin k):0<PolynomialBandShift.deg (F.ex i):=by
  rw [show PolynomialBandShift.deg (F.ex i)=∑j,F.ex i j from Finsupp.sum_fintype _ _ (fun _=>rfl)]
  by_contra! h;have zero:(∑j,F.ex i j)=0:=Nat.eq_zero_of_le_zero h
  apply F.pos i
  ext j;exact (Finset.sum_eq_zero_iff_of_nonneg (fun _ _=>Nat.zero_le _)).1 zero j (mem_univ _)
private theorem slot_known {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(j:Fin m→Fin p):
    ∃i,F.ex i=powerSlots j:=by
  apply F.complete
  · intro eq;have e:=degree_slots j;rw [eq] at e;exact (Nat.ne_of_gt mp) (by simpa [PolynomialBandShift.deg] using e.symm)
  · exact (degree_slots j).le.trans mb
def packedSlot {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(j:Fin m→Fin p):Fin k:=(slot_known F mp mb j).choose
theorem packed_slot_eq {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(j:Fin m→Fin p):
    F.ex (packedSlot F mp mb j)=powerSlots j:=(slot_known F mp mb j).choose_spec
theorem packed_feature {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(j:Fin m→Fin p)(x:Vec p):
    features F (packedSlot F mp mb j) x=∏t,x (j t):=by
  rw [features,packed_slot_eq,powerSlots,monomial_sum_one,map_prod]
  simp [eval_monomial,Finsupp.prod_single_index]
def packedLin {p k}(F:Frame p k 4)(j:Fin p):Fin k:=packedSlot F (by decide : 0<1) (by decide) (fun _=>j)
theorem packed_linear {p k}(F:Frame p k 4)(j:Fin p)(x:Vec p):features F (packedLin F j) x=x j:=by
  simpa [packedLin] using packed_feature F (by decide:0<1) (by decide) (fun _=>j) x
theorem packed_injective {p k}(F:Frame p k 4):Function.Injective (packedLin F):=by
  intro i j eq;by_contra ij
  let x:Vec p:=Pi.single i 1
  have t:=congrArg (fun k=>features F k x) eq
  simp only [packed_linear] at t
  simp [x,Pi.single_eq_of_ne (Ne.symm ij)] at t

def gatherData {p k}(F:Frame p k 4)(v:EV k):QuarticData p:=
  (fun i=>v (packedLin F i),fun i j=>v (packedSlot F (by decide:0<2) (by decide) ![i,j]),
    fun l=>v (packedSlot F (by decide:0<3) (by decide) l),fun l=>v (packedSlot F (by decide:0<4) (by decide) l))

theorem packed_scaled_slot {p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(l:Fin m→Fin p)(h:ℝ)(v:EV k):
    let d:=fun i=>PolynomialBandShift.deg (F.ex i)
    (qrowLoad d h v) (packedSlot F mp mb l)=h^(m-1)*v (packedSlot F mp mb l) ∧
    (qfitLoad d h v) (packedSlot F mp mb l)=(if m=1 then h else 1)*v (packedSlot F mp mb l):=by
  intro d
  have dg:d (packedSlot F mp mb l)=m:=by dsimp [d];rw [packed_slot_eq,degree_slots]
  constructor
  · change h^(d _-1)*v _=_;rw [dg]
  · change (if d _=1 then h else 1)*v _=_;rw [dg]

def physicalLift {p k}(F:Frame p k 4)(h:ℝ)(x:Vec p):EV k:=
  qrowLoad (fun i=>PolynomialBandShift.deg (F.ex i)) h (h • rawLift F x)

theorem physical_slot_sum {n p k m}(F:Frame p k 4)(mp:0<m)(mb:m≤4)(l:Fin m→Fin p)(h:ℝ)(x:Rows n p):
    let d:=fun i=>PolynomialBandShift.deg (F.ex i)
    qfitLoad d h (∑i,physicalLift F h (x i)) (packedSlot F mp mb l)=
      (if m=1 then h else 1)*h^m*(∑i,∏t,x i (l t)):=by
  intro d
  rw [(packed_scaled_slot F mp mb l h _).2]
  have eq:((∑i,physicalLift F h (x i)):EV k) (packedSlot F mp mb l)=h^m*∑i,∏t,x i (l t):=by
    have coord:((∑i,physicalLift F h (x i)):EV k) (packedSlot F mp mb l)=∑i,physicalLift F h (x i) (packedSlot F mp mb l):=map_sum (EuclideanSpace.proj (𝕜:=ℝ) (packedSlot F mp mb l)) (fun i:Fin n=>physicalLift F h (x i)) univ
    rw [coord,Finset.mul_sum]
    apply sum_congr rfl;intro i _
    rw [physicalLift,(packed_scaled_slot F mp mb l h _).1]
    change h^(m-1)*(h*features F (packedSlot F mp mb l) (x i))=_
    rw [packed_feature,←mul_assoc,←pow_succ,show m-1+1=m by omega]
  rw [eq];ring

theorem gather_sample_exact {n p k}(F:Frame p k 4)(h:ℝ)(x:Rows n p):
    let d:=fun i=>PolynomialBandShift.deg (F.ex i)
    gatherData F (qfitLoad d h (∑i,physicalLift F h (x i)))=obsData h x:=by
  intro d
  have z:=@physical_slot_sum n p k
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · funext i;change qfitLoad d h _ (packedLin F i)=_
    rw [packedLin,z];simp [obsData,U,mul_assoc]
  · funext i j;change qfitLoad d h _ (packedSlot F _ _ ![i,j])=_
    rw [z];simp [obsData,V₂,Fin.prod_univ_two]
  · funext l;change qfitLoad d h _ (packedSlot F _ _ l)=_
    rw [z];simp [obsData,V₃,Fin.prod_univ_three]
  · funext l;change qfitLoad d h _ (packedSlot F _ _ l)=_
    rw [z];simp [obsData,V₄,Fin.prod_univ_four]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.gather_sample_exact
