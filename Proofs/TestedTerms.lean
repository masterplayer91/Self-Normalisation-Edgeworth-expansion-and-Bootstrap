import JetLift
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments
open scoped BigOperators

private theorem selectBox {p} (e d:ℕ) (f:List (Slot p)→ℝ):
    boxAt e (fun w=>if grade degree w=d then f w else 0)=if e=d then boxAt d f else 0:=by
  by_cases ed:e=d
  · subst d;rw [if_pos rfl];unfold boxAt
    apply Finset.sum_congr rfl;intro r _
    apply Finset.sum_congr rfl;intro pat _
    split
    · rename_i pe;apply Finset.sum_congr rfl;intro lab _
      simp [makeDegree,pe]
    · rfl
  · rw [if_neg ed];unfold boxAt
    apply Finset.sum_eq_zero;intro r _;apply Finset.sum_eq_zero;intro pat _
    split
    · rename_i pe;apply Finset.sum_eq_zero;intro lab _
      simp [makeDegree,pe,ed]
    · rfl

theorem evalHomogeneousTerms {p} (T:Terms p) (d:ℕ) (f D:List (Slot p)→ℝ)
    (proj:∀w,wordCoefficient T w=(if grade degree w=d then f w else 0)):
    (T.map (fun a=>a.1*D a.2)).sum=boxAt d (fun w=>f w*D w):=by
  let K:=d+(T.map (fun t=>grade degree t.2)).sum
  have cap (t:ℝ×List (Slot p)) (ht:t∈T):grade degree t.2≤K:=by
    have aux (L:List (ℝ×List (Slot p))) (h:t∈L):grade degree t.2≤(L.map fun a=>grade degree a.2).sum:=by
      induction L with
      | nil=>simp at h
      | cons x xs ih=>
        rcases List.mem_cons.mp h with eq|mem
        · subst x;simp
        · have u:=ih mem;simp only [List.map_cons,List.sum_cons];omega
    have v:=aux T ht;dsimp [K];omega
  rw [←termsAction K T D cap]
  have eq (w:List (Slot p)):wordCoefficient T w*D w=(if grade degree w=d then f w*D w else 0):=by
    rw [proj];split <;>simp
  simp_rw [eq]
  unfold boxAction
  simp_rw [selectBox]
  rw [Finset.sum_ite_eq',if_pos (Finset.mem_range.mpr (show d<K+1 by dsimp [K];omega))]

/-- The polynomial tested on all rectangles is exactly the homogeneous
list-valued Taylor polynomial whose scalar evaluation enters the iid
sample contour comparison. Sums use the original evalWord calculus. -/
theorem QmTermsAtRectangle {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n m:ℕ)
    (A:Fin p→Fin p→ℝ) (B:Set (Vec p)):
    (∑d∈Finset.range (m+1),((QmTerms P τ n m d).map (fun t=>t.1*evalWord (gaussianBoundary A B) t.2 0)).sum)=
    testedQm P τ n m A B:=by
  unfold testedQm boxAction
  apply Finset.sum_congr rfl;intro d _
  exact evalHomogeneousTerms (QmTerms P τ n m d) d (Qm P τ n m) (fun z=>evalWord (gaussianBoundary A B) z 0) (QmTermsExact P std τ n m d)

end SelfNormalized.RowCoefficient
