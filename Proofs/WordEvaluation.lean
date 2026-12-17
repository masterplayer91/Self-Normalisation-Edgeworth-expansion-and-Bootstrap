import WordMoments

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk
open Specification Experiments

def termsAt {p} (z:Slot p→ℂ) (C:Terms p) :ℂ :=
  (C.map (fun e=>(e.1:ℂ)*(e.2.map z).prod)).sum

theorem flat_sum_at {α β M:Type*} [AddMonoid M] (l:List α) (f:α→List β) (g:β→M) :
  ((l.flatMap f).map g).sum=(l.map fun i=>((f i).map g).sum).sum := by
  induction l with | nil=>simp | cons x xs ih=>simp [ih]
theorem filter_sum_at {α β M:Type*} [AddMonoid M] (l:List α) (f:α→Option β) (g:β→M) :
  ((l.filterMap f).map g).sum=(l.map fun i=>((f i).map g).getD 0).sum := by
  induction l with | nil=>simp | cons x xs ih=>cases h:f x <;>simp [h,ih]

private lemma listToRange (n:ℕ) : (List.range n).toFinset=Finset.range n := by ext i;simp

theorem eval_rowPlus {p} (P:RowLaw p) (z:Slot p→ℂ) {d:ℕ} (hd:0<d) :
    termsAt z (rowPlus P d)=
      ∑ w:AllWords (Slot p) d,if totalDegree degree w.2=d then
         (rowMomentWord (P:Measure (Vec p)) feature w.2:ℂ)*(∏j,z (w.2 j)) else 0 := by
  classical
  unfold termsAt rowPlus
  rw [if_neg hd.ne',flat_sum_at,Fintype.sum_sigma]
  simp_rw [filter_sum_at,Finset.sum_map_toList]
  rw [←List.sum_toFinset _ List.nodup_range]
  simp only [listToRange]
  rw [Finset.sum_range]
  apply Finset.sum_congr rfl;intro k _
  apply Finset.sum_congr rfl;intro w _
  by_cases eg:(∑i,degree (w i))=d <;>
    simp [eg,totalDegree,rowMomentWord,List.map_ofFn,List.prod_ofFn,Function.comp_def]

theorem rowPlus_projection {p} (P:RowLaw p) {K:ℝ} (hK:0≤K)
    (bound:∀ᵐ x ∂(P:Measure (Vec p)),∀i,‖feature x i‖≤K) (z:Slot p→ℂ) (d:ℕ) :
    termsAt z (rowPlus P d) = if d=0 then 0 else
      markedRowCoefficient (P:Measure (Vec p)) (projectSlots feature z false) (projectSlots feature z true) d := by
  split_ifs with h
  · simp [h,rowPlus,termsAt]
  · rw [eval_rowPlus P z (Nat.pos_of_ne_zero h)]
    symm;apply expected_word_layer _ _ _ _ hK bound
    rintro (i|i) <;> simp only [feature,Sum.elim_inl,Sum.elim_inr] <;> fun_prop

theorem eval_scale {p} (z:Slot p→ℂ) (x:ℝ) (C:Terms p) :
    termsAt z (termScale x C)=(x:ℂ)*termsAt z C := by
  simp [termsAt,termScale,List.map_map,Function.comp_def,mul_assoc,List.sum_map_mul_left]
theorem eval_mul {p} (z:Slot p→ℂ) (C D:Terms p) :
    termsAt z (termMul C D)=termsAt z C *termsAt z D := by
  unfold termsAt termMul
  rw [flat_sum_at]
  simp only [List.map_map,Function.comp_def,Complex.ofReal_mul,List.map_append,List.prod_append]
  have e (x y:ℂ) (w v:List ℂ):x*y*(w.prod*v.prod)=(x*w.prod)*(y*v.prod) := by ring
  simp only [Function.comp_def,e,List.sum_map_mul_left,List.sum_map_mul_right]

def coeffPower (a:ℕ→ℂ) :ℕ→ℕ→ℂ
  | 0,d=>if d=0 then 1 else 0
  | k+1,d=>∑ j∈Finset.range (d+1),a j*coeffPower a k (d-j)

theorem eval_jetPow {p} (z:Slot p→ℂ) (J:Jet p) (k d:ℕ) :
    termsAt z (jetPow J k d)=coeffPower (fun d=>termsAt z (J d)) k d := by
  induction k generalizing d with
  | zero=>simp [jetPow,coeffPower];split_ifs <;>simp [termsAt]
  | succ k ih=>
    change termsAt z (prodJet J (jetPow J k) d)=_
    unfold termsAt prodJet
    rw [flat_sum_at,←List.sum_toFinset _ List.nodup_range]
    simp only [listToRange,coeffPower]
    apply Finset.sum_congr rfl;intro i _
    exact (eval_mul z (J i) (jetPow J k (d-i))).trans (by rw [ih];rfl)
end SelfNormalized.ProjectionDisk
