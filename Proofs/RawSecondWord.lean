import CubicAction
import CubeTensorMoments

open MeasureTheory Finset Real Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments RowCoefficient OperatorCylinder CubeTensorMoments

private theorem onePower {p} (f:List (Slot p)→ℝ)(w:List (Slot p)):
    wordPower f 1 w=if 0<grade degree w then f w else 0:=by
  rw [wordPower,Finset.sum_eq_single w.length]
  · simp [wordPower]
  · intro i hi h
    have hh:i<w.length:=by have:=Finset.mem_range.mp hi;omega
    have nd:w.drop i≠[]:=by simpa using hh
    simp [wordPower,nd]
  · simp

private theorem first_genuine {p}(P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)(w:List (Slot p)):
    (if grade degree w=3 then cw P w else 0)=cubicWord P w:=by
  rw [←firstWord P std m,edgeJetWord]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.cast_one,inv_one,one_mul,
    Nat.factorial_one,Nat.mul_zero,Nat.mul_one,Nat.add_zero,onePower]
  by_cases g:grade degree w=3
  · simp [g,genuine]
  · have nil: (if grade degree w=1 then wordPower (genuine P 2) 0 w else 0)=0:=by
      cases w <;> simp [wordPower,grade]
    simp [g,nil]

/-- The second signed word is a fourth logarithmic word and one ordered
convolution of two third words. Both terms here are the literal coefficients
of the manuscript's cumulant jet. The identity also holds at atoms. -/
theorem second_word_quartic_cubic {p}(P:RowLaw p)(std:standardRows P){M:ℝ}(m:momentBound P 3 M)
    (w:List (Slot p)) :
    wordCoefficient (edgeJet P 4 2) w =
      (if grade degree w=4 then cw P w else 0)+
      (∑i∈range (w.length+1),cubicWord P (w.take i)*cubicWord P (w.drop i))/2 := by
  have splitg(i:ℕ):grade degree (w.take i)+grade degree (w.drop i)=grade degree w:=by simp [grade,←List.sum_append,←List.map_append]
  have a0 : (if grade degree w=2 then wordPower (genuine P 4) 0 w else 0)=0:=by
    cases w <;> simp [wordPower,grade]
  have a1: (if grade degree w=4 then wordPower (genuine P 4) 1 w else 0)=
      (if grade degree w=4 then cw P w else 0):=by rw [onePower];split_ifs <;> simp_all [genuine]
  have pw: (if grade degree w=6 then wordPower (genuine P 4) 2 w else 0)=
      ∑i∈range (w.length+1),cubicWord P (w.take i)*cubicWord P (w.drop i):=by
    by_cases g:grade degree w=6
    · rw [if_pos g,wordPower];apply sum_congr rfl;intro i _
      rw [onePower,←first_genuine P std m (w.take i),←first_genuine P std m (w.drop i)]
      let a:=grade degree (w.take i);let b:=grade degree (w.drop i)
      have ab:a+b=6:=(splitg i).trans g
      change (if 0<a then (if 3≤a ∧ a≤5 then _ else 0) else 0)*
        (if 0<b then (if 3≤b ∧ b≤5 then _ else 0) else 0)=
        (if a=3 then _ else 0)*(if b=3 then _ else 0)
      split_ifs <;> first | rfl | omega | simp_all
    · rw [if_neg g];symm;apply sum_eq_zero;intro i _
      rw [←first_genuine P std m (w.take i),←first_genuine P std m (w.drop i)]
      have h:=splitg i
      split_ifs with u v <;> simp_all
  rw [edgeJetWord]
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.factorial_zero,Nat.factorial_one,
    Nat.factorial_succ,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat,Nat.mul_zero,Nat.mul_one,Nat.add_zero,
    one_mul,mul_one,inv_one,reduceCtorEq,Nat.reduceAdd,Nat.reduceMul]
  rw [a0,a1,pw,Finset.sum_range_succ];ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.second_word_quartic_cubic
