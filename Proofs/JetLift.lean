import Total
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real
open scoped BigOperators

def normalizedLog {p} (P:RowLaw p) (τ:ℝ) (n:ℕ) (d:ℕ):Terms p:=
  termScale ((n:ℝ)*((√n)⁻¹)^d)
    (logRow (clippedLaw P τ) d ++ (if d≤2 then termScale (-1) (logRow P d) else []))

def QmTerms {p} (P:RowLaw p) (τ:ℝ) (n m d:ℕ):Terms p:=
  (List.range (m+1)).flatMap (fun k=>termScale (k.factorial:ℝ)⁻¹ (jetPow (normalizedLog P τ n) k d))

theorem normalizedLogExact {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n d:ℕ) (w:List (Slot p)):
    wordCoefficient (normalizedLog P τ n d) w=if 0<d ∧ grade degree w=d then
      scaled n (√n)⁻¹ (remainderLog P (clippedLaw P τ)) w else 0:=by
  have app (x y:Terms p):wordCoefficient (x++y) w=wordCoefficient x w+wordCoefficient y w:=by simp [wordCoefficient]
  rw [normalizedLog,scaleExact,app]
  by_cases g:grade degree w=d
  · by_cases de:d=0
    · simp [de,logRow,wordCoefficient,termScale]
    · have h:0<d:=Nat.pos_of_ne_zero de
      by_cases two:d≤2
      · simp only [if_pos two,if_pos (And.intro h g),scaleExact,scaled,remainderLog]
        rw [←gaussianCancellation P std w (g.trans_le two)]
        simp only [cw,g];ring
      · have vanish:gaussianWord P w=0:=by unfold gaussianWord;split <;>simp [grade,degree] at g ⊢ <;>omega
        simp only [if_neg two,if_pos (And.intro h g),scaled,remainderLog,vanish,sub_zero,cw,g]
        simp [wordCoefficient,h]
  · have z (Q:RowLaw p):wordCoefficient (logRow Q d) w=0:=by rw [logRowExact,if_neg g]
    have bad:¬(0<d∧grade degree w=d):=by simp [g]
    by_cases two:d≤2
    · simp only [if_pos two,if_neg bad,scaleExact,z,mul_zero,add_zero]
    · simp only [if_neg two,if_neg bad,z];simp [wordCoefficient]

theorem gradedPowerExact {p} (T:Jet p) (f:List (Slot p)→ℝ)
    (entry:∀d w,wordCoefficient (T d) w=if 0<d ∧ grade degree w=d then f w else 0)
    (k d:ℕ) (w:List (Slot p)):
    wordCoefficient (jetPow T k d) w=
      if grade degree w=d then wordPower f k w else 0:=by
  classical
  induction k generalizing w d with
  | zero=>
    simp only [jetPow,wordPower]
    by_cases de:d=0 <;> by_cases we:w=[] <;> simp [de,we,wordCoefficient,eq_comm,grade]
  | succ k ih=>
    rw [jetPow,prodJetExact,Finset.sum_comm]
    simp only [entry,ih,wordPower]
    rw [show (if grade degree w=d then
       ∑i∈Finset.range (w.length+1), (if 0<grade degree (w.take i) then f (w.take i) else 0)*
        wordPower f k (w.drop i) else 0)=
       ∑i∈Finset.range (w.length+1),
        (if grade degree w=d then (if 0<grade degree (w.take i) then f (w.take i) else 0)*
        wordPower f k (w.drop i) else 0) by split <;> simp]
    apply Finset.sum_congr rfl;intro i _
    have sl:=gradeCut w i
    let u:=grade degree (w.take i)
    let v:=grade degree (w.drop i)
    change (∑j∈Finset.range (d+1),(if 0<j∧u=j then f (w.take i) else 0)*
      (if v=d-j then wordPower f k (w.drop i) else 0))=_
    by_cases ud:u≤d
    · rw [Finset.sum_eq_single u]
      · by_cases h:grade degree w=d
        · have e:v=d-u:=by dsimp [v,u];omega
          simp [h,e,u]
        · have ne:v≠d-u:=by dsimp [v,u] at *;omega
          simp [ne,h]
      · intro j _ ne;simp [Ne.symm ne]
      · intro ou;exact False.elim (ou (Finset.mem_range.mpr (by omega)))
    · have h:grade degree w≠d:=by dsimp [u,v] at *;omega
      rw [if_neg h];apply Finset.sum_eq_zero
      intro j hj
      have ne:u≠j:=by have l:=Finset.mem_range.mp hj;omega
      simp [ne]


theorem normalizedPowerExact {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n k d:ℕ) (w:List (Slot p)):
    wordCoefficient (jetPow (normalizedLog P τ n) k d) w=if grade degree w=d then
      wordPower (scaled n (√n)⁻¹ (remainderLog P (clippedLaw P τ))) k w else 0:=
  gradedPowerExact _ _ (normalizedLogExact P std τ n) k d w

private theorem flatSum {α β:Type*} (L:List α) (f:α→List β) (g:β→ℝ) :
    ((L.flatMap f).map g).sum=(L.map fun x=>((f x).map g).sum).sum:=by
  induction L with
  | nil=>simp
  | cons x xs ih=>simp [ih]

theorem QmTermsExact {p} (P:RowLaw p) (std:standardRows P) (τ:ℝ) (n m d:ℕ) (w:List (Slot p)):
    wordCoefficient (QmTerms P τ n m d) w=if grade degree w=d then Qm P τ n m w else 0:=by
  unfold QmTerms wordCoefficient
  rw [flatSum,←List.sum_toFinset _ List.nodup_range,show (List.range (m+1)).toFinset=Finset.range (m+1) by ext a;simp]
  change (∑k∈Finset.range (m+1),wordCoefficient (termScale (k.factorial:ℝ)⁻¹ (jetPow (normalizedLog P τ n) k d)) w)=_
  simp_rw [scaleExact,normalizedPowerExact P std];by_cases g:grade degree w=d <;> simp [g,Qm,wordExp]

end SelfNormalized.RowCoefficient
