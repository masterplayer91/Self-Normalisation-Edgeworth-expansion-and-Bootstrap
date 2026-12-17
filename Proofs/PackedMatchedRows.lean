import PackedQuarticRows
import PopulationMatchedRows
import Mathlib.Data.Finsupp.Multiset
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalReservoir BootstrapInterpolation EmpiricalCalibration
open PolynomialBandShift (Frame features deg)

theorem linear_presentation {p k}(F:Frame p k 4)(j:Fin k)(dj:deg (F.ex j)=1):
    ∃i:Fin p, j=packedLin F i:=by
  have c:(F.ex j).toMultiset.card=1:=(Finsupp.card_toMultiset _).trans dj
  obtain ⟨i,hi⟩:=Multiset.card_eq_one.mp c
  refine ⟨i,F.inj ?_⟩
  rw [packedLin,packed_slot_eq]
  have t:=congrArg Multiset.toFinsupp hi
  simpa [powerSlots] using t

theorem quadratic_presentation {p k}(F:Frame p k 4)(j:Fin k)(dj:deg (F.ex j)=2):
    ∃v:Fin p×Fin p,j=packedSlot F (by decide:0<2) (by decide) ![v.1,v.2]:=by
  have c:(F.ex j).toMultiset.card=2:=(Finsupp.card_toMultiset _).trans dj
  obtain ⟨i,l,hi⟩:=Multiset.card_eq_two.mp c
  refine ⟨(i,l),F.inj ?_⟩
  rw [packed_slot_eq]
  have zz:({i,l}:Multiset (Fin p))={i}+{l}:=rfl
  have t:=congrArg Multiset.toFinsupp hi
  change (Finsupp.toMultiset (F.ex j)).toFinsupp=({i,l}:Multiset (Fin p)).toFinsupp at t
  rw [zz,Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Multiset.toFinsupp_singleton] at t
  simpa [powerSlots,Fin.sum_univ_two] using t

def pairOf {p k}(F:Frame p k 4)(i:Fin k)(di:deg (F.ex i)=2):Fin p×Fin p:=(quadratic_presentation F i di).choose

def basisOne {p k}(F:Frame p k 4)(h:ℝ)(i:Fin p):EV k:=EuclideanSpace.single (packedLin F i) h
def basisTwo {p k}(F:Frame p k 4)(h:ℝ)(i j:Fin p):EV k:= (EuclideanSpace.equiv (Fin k) ℝ).symm
  (fun l=>if u:deg (F.ex l)=2 then if pairOf F l u=(i,j) then h^2 else 0 else 0)

def part {p k}(F:Frame p k 4)(d:ℕ)(h:ℝ)(x:Vec p):EV k:=(EuclideanSpace.equiv (Fin k) ℝ).symm
  (fun l=>if deg (F.ex l)=d then h^d*features F l x else 0)

theorem basis_one_coordinates {p k}(F:Frame p k 4)(h:ℝ)(x:Vec p):
    (∑i,x i • basisOne F h i)=part F 1 h x:=by
  ext l
  change (EuclideanSpace.proj (𝕜:=ℝ) l) (∑i,x i • basisOne F h i)=_
  rw [map_sum]
  simp only [map_smul,smul_eq_mul]
  by_cases d:deg (F.ex l)=1
  · obtain ⟨j,rfl⟩:=linear_presentation F l d
    simp [basisOne,EuclideanSpace.single_apply,(packed_injective F).eq_iff,part,d,packed_linear,mul_comm]
  · have neq(i:Fin p):packedLin F i≠l:=by
      rintro rfl;apply d;change deg (F.ex (packedSlot F _ _ _))=1
      rw [packed_slot_eq,degree_slots]
    have neq'(i:Fin p):l≠packedLin F i:=Ne.symm (neq i)
    simp [basisOne,EuclideanSpace.single_apply,neq,neq',part,d]
theorem basis_two_coordinates {p k}(F:Frame p k 4)(h:ℝ)(x:Vec p):
    (∑i,∑j,(x i*x j) • basisTwo F h i j)=part F 2 h x:=by
  ext l
  change (EuclideanSpace.proj (𝕜:=ℝ) l) (∑i,∑j,(x i*x j) • basisTwo F h i j)=_
  simp only [map_sum,map_smul,smul_eq_mul]
  by_cases d:deg (F.ex l)=2
  · have eq:= (quadratic_presentation F l d).choose_spec
    change l=packedSlot F _ _ ![(pairOf F l d).1,(pairOf F l d).2] at eq
    have f:features F l x=x (pairOf F l d).1*x (pairOf F l d).2:=by
      conv_lhs=>rw [eq,packed_feature,Fin.prod_univ_two]
      rfl
    change (∑i,∑j,x i*x j*(if u:deg (F.ex l)=2 then if pairOf F l u=(i,j) then h^2 else 0 else 0))=_
    simp [d,Prod.mk.injEq,Prod.ext_iff,ite_and,apply_ite,part,f,mul_comm]
  · simp [basisTwo,part,d]

theorem physical_sum_parts {p k}(F:Frame p k 4)(h:ℝ)(x:Vec p):
    physicalLift F h x=part F 1 h x+part F 2 h x+part F 3 h x+part F 4 h x:=by
  ext i
  change h^(deg (F.ex i)-1)*(h*features F i x)=
    (if deg (F.ex i)=1 then _ else 0)+(if deg (F.ex i)=2 then _ else 0)+
    (if deg (F.ex i)=3 then _ else 0)+(if deg (F.ex i)=4 then _ else 0)
  have pos:=degree_pos_frame F i
  have up:=F.bound i
  have cases:deg (F.ex i)=1 ∨ deg (F.ex i)=2 ∨ deg (F.ex i)=3 ∨ deg (F.ex i)=4:=by omega
  rcases cases with e|e|e|e <;> rw [e] <;> norm_num <;> ring

def higherPair {p k}(F:Frame p k 4)(h:ℝ)(b:Bool)(x:Vec p×Vec p):EV k:=
  if b then part F 3 h x.1+part F 4 h x.1 else 0

def nativePair {p k}(F:Frame p k 4)(P:RowLaw p)(h:ℝ)(A:Matrix (Fin p) (Fin p) ℝ):Marks (Vec p×Vec p) (EV k):=
  liftedPair ((P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)) Prod.fst
    (fun x i=>gaussLin (A i) x.2) (basisOne F h) (basisTwo F h) (higherPair F h)

theorem native_match {p k}(F:Frame p k 4)(P:RowLaw p)(std:standardRows P){κ K:ℝ}
    (kp:0≤κ)(sp:spectralBounds P κ K)(h:ℝ):
    ∃A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P ∧
    MatchedPrimitives ((P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)) (nativePair F P h A) ∧
    ∀x,(nativePair F P h A).r true x=physicalLift F h x.1:=by
  obtain ⟨A,fac,mat⟩:=population_matched_rows P std kp sp (basisOne F h) (basisTwo F h) (higherPair F h)
  refine ⟨A,fac,mat,?_⟩
  intro x
  change (∑i,x.1 i • basisOne F h i)+(∑i,∑j,(x.1 i*x.1 j) • basisTwo F h i j)+(part F 3 h x.1+part F 4 h x.1)=_
  rw [basis_one_coordinates,basis_two_coordinates,physical_sum_parts,add_assoc]
  abel
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_match
