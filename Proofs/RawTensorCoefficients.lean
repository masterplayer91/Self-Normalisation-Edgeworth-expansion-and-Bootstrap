import RawQuarticWords
import RawCubeMarkChart

open MeasureTheory Finset Real Set Matrix
open scoped BigOperators Matrix ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments OperatorCylinder RowCoefficient CubeTensorMoments CubeDensityChart

private def pick4 (i j k l:Fin p):Slots p 4:=![i,j,k,l]
private def pick3' (i j k:Fin p):Slots p 3:=![i,j,k]
private theorem four_pick {p}(P:RowLaw p)(i j k l:Fin p):
    moment P 4 (pick4 i j k l)=fourth P i j k l:=by
  simp [moment,mark,pick4,fourth,Fin.prod_univ_succ,mul_assoc]
private theorem three_pick {p}(P:RowLaw p)(i j k:Fin p):
    moment P 3 (pick3' i j k)=third P i j k:=by
  simp [moment,mark,pick3',third,Fin.prod_univ_succ,mul_assoc]

def cubeFourthBase {p}(R:Entries p):List (Slot p)→ℝ
 | [.inr _,.inr _]=> -(1/2)
 | [.inr _,.inl i,.inl j] | [.inl i,.inr _,.inl j] | [.inl i,.inl j,.inr _] => -(R i j/6)
 | [.inl i,.inl j,.inl k,.inl l] => -(R i j*R k l/8)
 | _=>0

def cubeFourthWeight {p}(w:List (Slot p))(a:Slots p 4):ℝ:=
  match w with
  | [.inr i,.inr j] => if a=pick4 i i j j then 1/2 else 0
  | [.inr k,.inl i,.inl j] | [.inl i,.inr k,.inl j] | [.inl i,.inl j,.inr k] => if a=pick4 i j k k then 1/6 else 0
  | [.inl i,.inl j,.inl k,.inl l] => if a=pick4 i j k l then 1/24 else 0
  | _ => 0

def cubeCubicWeight {p}(w:List (Slot p))(a:Slots p 3):ℝ:=
  match w with
  | [.inl i,.inl j,.inl k] => if a=pick3' i j k then 1/6 else 0
  | [.inl i,.inr j] | [.inr j,.inl i] => if a=pick3' j j i then 1/2 else 0
  | _ => 0

private theorem weight_fourth {p}(P:RowLaw p)(w:List (Slot p)):
    fourthWordModel (correl P) (fourth P) w=cubeFourthBase (correl P) w + lin (cubeFourthWeight w) (moment P 4):=by
  unfold fourthWordModel;split <;> simp_all [cubeFourthBase,cubeFourthWeight,lin,ite_mul,four_pick] <;> ring

private theorem weight_cubic {p}(P:RowLaw p)(w:List (Slot p)):
    cubicWord P w=lin (cubeCubicWeight w) (moment P 3):=by
  unfold cubicWord;split <;> simp_all [cubeCubicWeight,lin,ite_mul,three_pick] <;> ring

def cubePairWeight {p}(w:List (Slot p))(a b:Slots p 3):ℝ:=
  (∑i∈range (w.length+1),cubeCubicWeight (w.take i) a*cubeCubicWeight (w.drop i) b)/2

private theorem sum_products {ι α:Type*}[Fintype α](S:Finset ι)(l r:ι→α→ℝ)(T:α→ℝ):
    (∑i∈S,lin (l i) T*lin (r i) T)/2=CubeTensorMoments.bil (fun a b=>(∑i∈S,l i a*r i b)/2) T T:=by
  unfold lin CubeTensorMoments.bil
  simp only [Finset.sum_mul,Finset.mul_sum,Finset.sum_div]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro a _
  rw [Finset.sum_comm]
  apply sum_congr rfl;intro b _
  apply sum_congr rfl;intro i _;ring

theorem weight_pair {p}(P:RowLaw p)(w:List (Slot p)):
    (∑i∈range (w.length+1),cubicWord P (w.take i)*cubicWord P (w.drop i))/2=
      CubeTensorMoments.bil (cubePairWeight w) (moment P 3) (moment P 3):=by
  simp_rw [weight_cubic P]
  exact sum_products (range (w.length+1)) (fun i=>cubeCubicWeight (w.take i)) (fun i=>cubeCubicWeight (w.drop i)) (moment P 3)

/-- Literal fourth and paired-third moment tensors. No abstract Edgeworth
coefficient hypothesis is required at this step. -/
theorem second_word_tensors {p}(P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 4 M)(w:List (Slot p)):
    wordCoefficient (edgeJet P 4 2) w=cubeFourthBase (correl P) w+lin (cubeFourthWeight w) (moment P 4)+
      CubeTensorMoments.bil (cubePairWeight w) (moment P 3) (moment P 3):=by
  rw [second_word_quartic_cubic P std (cubicMomentBound P (by norm_num : (3:ℝ)≤4) m),quartic_word P std m,weight_fourth,weight_pair]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.second_word_tensors
