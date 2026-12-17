import RawNativeReference
open Finset
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification OperatorCylinder RowCoefficient
def taggedSum {p r}(f:List (Slot p)→ℝ)(s:Fin r→Bool):ℝ:=∑j:Fin r→Fin p,f (List.ofFn (make s j))

private theorem filter_grade {p}(d n:ℕ)(f:List (Slot p)→ℝ):
  boxAction n (fun w=>if grade degree w=d then f w else 0)=if d≤n then boxAt d f else 0:=by
  have A(i:ℕ):boxAt i (fun w=>if grade degree w=d then f w else 0)=if i=d then boxAt i f else 0:=by
    unfold boxAt;by_cases h:i=d
    · subst d;rw [if_pos rfl];apply sum_congr rfl;intro r _
      apply sum_congr rfl;intro t _;by_cases u:patternGrade t=i <;> simp [u,makeDegree]
    · rw [if_neg h];apply sum_eq_zero;intro r _;apply sum_eq_zero;intro t _
      by_cases u:patternGrade t=i <;> simp [u,h,makeDegree]
  simp [boxAction,A,Nat.lt_succ_iff]

private theorem box_filter {p}(d r:ℕ)(f:List (Slot p)→ℝ):
    (∑t:Fin r→Bool,if patternGrade t=d then ∑j:Fin r→Fin p,f (List.ofFn (make t j)) else 0)=
       ∑t∈(univ.filter (fun t:Fin r→Bool=>patternGrade t=d)),taggedSum f t:=by simp [sum_filter,taggedSum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
theorem grade_four_action {p}(f:List (Slot p)→ℝ):
    boxAction 6 (fun w=>if grade degree w=4 then f w else 0)=
    taggedSum f ![false,false,false,false]+(taggedSum f ![false,false,true]+taggedSum f ![false,true,false]+taggedSum f ![true,false,false])+taggedSum f ![true,true]:=by
  let S(r:ℕ):Finset (Fin r→Bool):=univ.filter (fun t=>patternGrade t=4)
  have e0:S 0=∅:=by decide
  have e1:S 1=∅:=by decide
  have e2:S 2={![true,true]}:=by decide
  have e3:S 3={![false,false,true],![false,true,false],![true,false,false]}:=by decide
  have e4:S 4={![false,false,false,false]}:=by decide
  have ab:(![false,false,true]:Fin 3→Bool)≠![false,true,false]:=by decide
  have ac:(![false,false,true]:Fin 3→Bool)≠![true,false,false]:=by decide
  have bc:(![false,true,false]:Fin 3→Bool)≠![true,false,false]:=by decide
  rw [filter_grade];norm_num only [reduceIte,show 4≤6 by decide,ite_true]
  unfold boxAt;simp_rw [box_filter]
  change (∑r∈range (4+1),∑t∈S r,taggedSum f t)=_
  simp only [sum_range_succ,sum_range_zero,e0,e1,e2,e3,e4,sum_empty,sum_singleton,zero_add]
  simp [ab,ac,bc];ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.grade_four_action
