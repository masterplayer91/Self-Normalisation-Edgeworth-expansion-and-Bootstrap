import Aggregate
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments Real
open scoped BigOperators

def slotTag {p} : Slot p→Bool := Sum.elim (fun _=>false) (fun _=>true)
def make {p r} (pat:Fin r→Bool) (lab:Fin r→Fin p): Fin r→Slot p:=
  fun i=>if pat i then .inr (lab i) else .inl (lab i)
def patternGrade {r} (pat:Fin r→Bool):ℕ:=∑i,if pat i then 2 else 1

theorem makeDegree {p r} (pat:Fin r→Bool) (lab:Fin r→Fin p):
    grade degree (List.ofFn (make pat lab))=patternGrade pat:=by
  simp only [grade,List.map_ofFn,List.sum_ofFn,patternGrade,Function.comp_apply]
  apply Finset.sum_congr rfl;intro i _;cases h:pat i <;> simp [make,h,degree]

private def labEquiv (p r:ℕ): (Fin r→Slot p) ≃ (Fin r→Bool)×(Fin r→Fin p) where
  toFun z:=(slotTag ∘ z,OperatorCylinder.Index ∘ z)
  invFun z:=make z.1 z.2
  left_inv z:=by funext i;cases h:z i <;> simp [make,slotTag,Function.comp_apply,h,OperatorCylinder.Index]
  right_inv z:=by
    rcases z with ⟨pat,lab⟩
    apply Prod.ext <;> funext i <;> cases h:pat i <;> simp [make,slotTag,Function.comp_apply,h,OperatorCylinder.Index]

def boxAt {p:ℕ} (d:ℕ) (f:List (Slot p)→ℝ):ℝ:=
  ∑r∈Finset.range (d+1),∑pat:Fin r→Bool, if patternGrade pat=d then
      ∑lab:Fin r→Fin p,f (List.ofFn (make pat lab)) else 0

def boxAction {p:ℕ} (m:ℕ) (f:List (Slot p)→ℝ):ℝ:=
  ∑d∈Finset.range (m+1),boxAt d f

private theorem boxAtEq {p:ℕ} (d:ℕ) (f:List (Slot p)→ℝ):
    boxAt d f=∑r∈Finset.range (d+1),∑z:Fin r→Slot p,if grade degree (List.ofFn z)=d then f (List.ofFn z) else 0:=by
  unfold boxAt;apply Finset.sum_congr rfl;intro r _
  rw [←(labEquiv p r).symm.sum_comp (fun z=>if grade degree (List.ofFn z)=d then f (List.ofFn z) else 0),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl;intro pat _;by_cases g:patternGrade pat=d
  · simp [labEquiv,makeDegree,g]
  · simp [labEquiv,makeDegree,g]

theorem boxAtAdd {p} (d:ℕ) (f g:List (Slot p)→ℝ):
    boxAt d (fun w=>f w+g w)=boxAt d f+boxAt d g:=by
  simp only [boxAt,Finset.sum_add_distrib]
  rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro r _
  rw [←Finset.sum_add_distrib];apply Finset.sum_congr rfl;intro pat _;split <;> simp [*]

theorem boxActionAdd {p} (m:ℕ) (f g:List (Slot p)→ℝ):
    boxAction m (fun w=>f w+g w)=boxAction m f+boxAction m g:=by simp [boxAction,boxAtAdd,Finset.sum_add_distrib]

theorem boxAtSmul {p} (d:ℕ) (c:ℝ) (f:List (Slot p)→ℝ):
    boxAt d (fun w=>c*f w)=c*boxAt d f:=by
  simp only [boxAt,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro r _
  apply Finset.sum_congr rfl;intro pat _;split <;> simp [*,Finset.mul_sum]

theorem boxActionSmul {p} (m:ℕ) (c:ℝ) (f:List (Slot p)→ℝ):
    boxAction m (fun w=>c*f w)=c*boxAction m f:=by simp [boxAction,boxAtSmul,Finset.mul_sum]

theorem boxActionSum {p} {α:Type*} (m:ℕ) (S:Finset α) (f:α→List (Slot p)→ℝ):
    boxAction m (fun w=>∑i∈S,f i w)=∑i∈S,boxAction m (f i):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp [boxAction,boxAt]
  | @insert i S hi ih=>simp only [Finset.sum_insert hi,boxActionAdd,ih]

private theorem boxAtPoint {p} (d:ℕ) (c:ℝ) (z:List (Slot p)):
    boxAt d (fun w=>if w=z then c else 0)=if grade degree z=d then c else 0:=by
  rw [boxAtEq]
  by_cases g:grade degree z=d
  · have len:=lengthLeDegree z
    rw [if_pos g,Finset.sum_eq_single z.length]
    · rw [Finset.sum_eq_single z.get]
      · simp [g]
      · intro y _ ny
        have eq:List.ofFn y≠z:=fun h=>ny (List.ofFn_injective (h.trans (List.ofFn_get z).symm))
        simp [eq]
      · simp
    · intro r _ nr;apply Finset.sum_eq_zero;intro y _
      have no:List.ofFn y≠z:=fun e=>nr (by simpa using congrArg List.length e)
      simp [no]
    · intro h;exact False.elim (h (Finset.mem_range.mpr (by omega)))
  · rw [if_neg g]
    apply Finset.sum_eq_zero;intro r _;apply Finset.sum_eq_zero;intro y _
    by_cases e:List.ofFn y=z <;> simp [e,g]

private theorem boxActionPoint {p} (m:ℕ) (c:ℝ) (z:List (Slot p)) (hm:grade degree z≤m):
    boxAction m (fun w=>if w=z then c else 0)=c:=by
  simp only [boxAction,boxAtPoint,Finset.sum_ite_eq,Finset.mem_range]
  simp [show grade degree z<m+1 by omega]

/-- Reindex an actual Terms list into slots, collecting all repeated words
once and preserving their coefficients. -/
theorem termsAction {p} (m:ℕ) (T:Terms p) (J:List (Slot p)→ℝ)
    (gradeOK:∀t∈T,grade degree t.2≤m):
    boxAction m (fun w=>wordCoefficient T w*J w)=(T.map (fun z=>z.1*J z.2)).sum:=by
  induction T with
  | nil=>simp [wordCoefficient,boxAction,boxAt]
  | cons t ts ih=>
    have e (w:List (Slot p)):wordCoefficient (t::ts) w*J w=
        (if w=t.2 then t.1*J t.2 else 0)+wordCoefficient ts w*J w:=by
      by_cases h:w=t.2 <;> simp [wordCoefficient,h,Ne.symm,add_mul]
    simp_rw [e]
    rw [boxActionAdd,boxActionPoint _ _ _ (gradeOK t (by simp)),ih (fun a h=>gradeOK a (by simp [h]))]
    rfl

theorem actualEdgeAction {p} (P:RowLaw p) (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (s j m:ℕ) (cap:3*j≤m):
    boxAction m (fun w=>wordCoefficient (edgeJet P s j) w*evalWord (gaussianBoundary A B) w 0)=
    signedCoefficient P A B s j:=termsAction m _ _ (fun t ht=>(CoefficientDegree.edgeJet_degree P s j t ht).trans cap)

private theorem edgeZero {p} (P:RowLaw p) (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (s:ℕ):
    signedCoefficient P A B s 0=gaussianBoundary A B 0:=by
  simp [signedCoefficient,edgeJet,show List.range (0+1)=[0] by decide,termScale,jetPow,evalWord]

theorem expansionAtWords {p} (P:RowLaw p) (A:Fin p→Fin p→ℝ) (B:Set (Vec p)) (s n m:ℕ)
    (pos:0<s) (cap:3*(s-1)≤m):
    boxAction m (fun w=>(∑j∈Finset.range s,(√n)⁻¹^j*wordCoefficient (edgeJet P s j) w)*
      evalWord (gaussianBoundary A B) w 0)=expansion P A B s n:=by
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [boxActionSum]
  simp_rw [boxActionSmul]
  have e (j) (mem:j∈Finset.range s): boxAction m (fun w=>wordCoefficient (edgeJet P s j) w*
    evalWord (gaussianBoundary A B) w 0)=signedCoefficient P A B s j:=by
    have h:=Finset.mem_range.mp mem;exact actualEdgeAction P A B s j m (by omega)
  have r:= Finset.sum_congr rfl (fun j mem=>congrArg (fun z:ℝ=>(√n)⁻¹^j*z) (e j mem))
  rw [r]
  cases s with
  | zero=>omega
  | succ s=>simp [expansion,Finset.sum_range_succ',edgeZero,add_comm]

end SelfNormalized.RowCoefficient
