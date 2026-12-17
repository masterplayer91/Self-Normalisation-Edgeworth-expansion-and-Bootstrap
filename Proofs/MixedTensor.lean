import MixedWords

open MeasureTheory ProbabilityTheory Set Real Filter Metric
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.GrowingGaussian
open Specification OperatorCylinder

/-- Canonical order for separately labelled translation and scatter directions. -/
def typedWord {a b p:ℕ} (x:Fin a→Fin p) (y:Fin b→Fin p) : List (Slot p) :=
    ((List.ofFn y).map Sum.inr)++((List.ofFn x).map Sum.inl)

def tensorMass {p:ℕ} (F:Params p→ℝ) (a b:ℕ) :=
    ∑x:Fin a→Fin p,∑y:Fin b→Fin p,|evalWord F (typedWord x y) 0|

private theorem mult_append {p} (k:Slot p) (u v:List (Slot p)) :
  wordMultiplicity k (u++v)=wordMultiplicity k u+wordMultiplicity k v := by
  induction u with
  | nil=>simp [wordMultiplicity]
  | cons j u ih=>simp [wordMultiplicity,ih];omega

private theorem posCounts {p} (s:List (Fin p)) :
    (∑j:Fin p,wordMultiplicity (.inl j) (s.map Sum.inl))=s.length ∧
    (∑j:Fin p,wordMultiplicity (.inr j) (s.map Sum.inl))=0 ∧
    (∑j:Fin p,wordMultiplicity (.inl j) (s.map Sum.inr))=0 ∧
    (∑j:Fin p,wordMultiplicity (.inr j) (s.map Sum.inr))=s.length := by
  induction s with
  | nil=>simp [wordMultiplicity]
  | cons i s ih=>
    simp only [List.map_cons,wordMultiplicity,Sum.inl.injEq,Sum.inr.injEq,Finset.sum_add_distrib,
      Sum.inl_ne_inr,Sum.inr_ne_inl,if_false,Finset.sum_ite_eq,Finset.mem_univ,if_true,Finset.sum_const_zero,
      ih.1,ih.2.1,ih.2.2.1,ih.2.2.2,List.length_cons,add_zero,true_and,zero_add]

private theorem typed_counts {p a b} (x:Fin a→Fin p) (y:Fin b→Fin p) :
    (∑j:Fin p,wordMultiplicity (.inl j) (typedWord x y))=a ∧
    (∑j:Fin p,wordMultiplicity (.inr j) (typedWord x y))=b := by
  have tx:=posCounts (List.ofFn x)
  have ty:=posCounts (List.ofFn y)
  simp only [typedWord,mult_append,Finset.sum_add_distrib,ty.2.2.1,tx.1,tx.2.1,ty.2.2.2,
    List.length_ofFn,zero_add,add_zero,and_self]

private theorem sum_cons {p n:ℕ} (F:(Fin (n+1)→Fin p)→ℝ) :
    ∑w,F w=∑j:Fin p,∑w:Fin n→Fin p,F (Fin.cons j w) := by
  let e:= Fin.consEquiv (fun _:Fin (n+1)=>Fin p)
  rw [←e.sum_comp F,Fintype.sum_prod_type];rfl

theorem mixed_mass_recursion {p:ℕ} (A H:Matrix (Fin p) (Fin p) ℝ) (sym:∀i j,H i j=H j i)
    (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l) (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x)
    (corr:∀i j,|(A*A.transpose) i j|≤1) {B:Set (Vec p)} (hB:MeasurableSet B) (a b:ℕ) :
    let F:=gaussianBoundary A B
    tensorMass F a (b+1) ≤ ((a:ℝ)/2+b)*tensorMass F a b+(1/2)*tensorMass F (a+2) b := by
  intro F
  let D (w:List (Slot p)):= evalWord F w 0
  have symm (w w':List (Slot p)) (h:List.Perm w w'):D w=D w':=boundary_word_perm A H inv hl lo hB h
  have one (w:List (Slot p)) (j:Fin p) :
      2*|D (w++[.inr j])| ≤ (2*(wordMultiplicity (.inr j) w:ℝ)+(wordMultiplicity (.inl j) w:ℝ))*|D w|+
        ∑i:Fin p,|D (w++[.inl i,.inl j])| := by
    let K:ℝ:=2*(wordMultiplicity (.inr j) w:ℝ)+(wordMultiplicity (.inl j) w:ℝ)
    have hk:0≤K:=by dsimp [K];positivity
    have id:=boundary_multiplicity_identity A H sym inv hl lo hB j w
    change 2*D (w++[.inr j])= -K*D w-∑i:Fin p,(A*A.transpose) j i*D (w++[.inl i,.inl j]) at id
    have id' := congrArg abs id
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at id'
    rw [id']
    apply (abs_sub _ _).trans
    simp only [abs_mul,abs_neg,abs_of_nonneg hk]
    apply add_le_add_left
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum;intro i _
    rw [abs_mul];simpa only [one_mul] using mul_le_mul_of_nonneg_right (corr j i) (abs_nonneg (D (w++[.inl i,.inl j])))
  have prep (x:Fin a→Fin p) (y:Fin b→Fin p) (j:Fin p) :
      D (typedWord x (Fin.cons j y))=D (typedWord x y++[.inr j]) := by
    apply symm; simp only [typedWord,List.ofFn_cons,List.map_cons,List.cons_append]
    exact List.perm_append_comm (l₁:=[(Sum.inr j : Slot p)]) (l₂:=_)
  have ins (x:Fin a→Fin p) (y:Fin b→Fin p) (j i:Fin p) :
      D (typedWord x y++[.inl i,.inl j])=D (typedWord (Fin.cons i (Fin.cons j x)) y) := by
    apply symm;simp only [typedWord,List.ofFn_cons,List.map_cons,List.append_assoc]
    exact List.Perm.append_left _ (List.perm_append_comm (l₁:=_) (l₂:=[(Sum.inl i : Slot p),Sum.inl j]))
  have step (x:Fin a→Fin p) (y:Fin b→Fin p) :
      (∑j:Fin p,|D (typedWord x (Fin.cons j y))|)≤
      ((a:ℝ)/2+b)*|D (typedWord x y)|+(1/2)*∑i:Fin p,∑j:Fin p,|D (typedWord (Fin.cons i (Fin.cons j x)) y)| := by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun j _=>one (typedWord x y) j)
    have hsc : (∑j:Fin p,(wordMultiplicity (.inr j) (typedWord x y):ℝ))=b := by exact_mod_cast (typed_counts x y).2
    have hnu : (∑j:Fin p,(wordMultiplicity (.inl j) (typedWord x y):ℝ))=a := by exact_mod_cast (typed_counts x y).1
    simp_rw [ins] at h
    rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.sum_mul,Finset.sum_add_distrib,←Finset.mul_sum,hsc,hnu,
      Finset.sum_comm (f:=fun j i=>|D (typedWord (Fin.cons i (Fin.cons j x)) y)|)] at h
    simp_rw [prep];linarith
  have all:= Finset.sum_le_sum (s:=Finset.univ) (fun x _=>Finset.sum_le_sum (s:=Finset.univ) (fun y _=>step x y))
  let N (x:Fin a→Fin p) (y:Fin b→Fin p) (j i:Fin p):=|D (typedWord (Fin.cons i (Fin.cons j x)) y)|
  have reidx : (∑x,∑y,∑i,∑j,N x y j i)=(∑i,∑j,∑x,∑y,N x y j i) := by
    simp_rw [Finset.sum_comm (f:=fun y i=>∑j,N _ y j i)]
    rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    simp_rw [Finset.sum_comm (f:=fun y j=>N _ y j i)]
    rw [Finset.sum_comm]
  have index0 : tensorMass F a (b+1)=(∑x:Fin a→Fin p,∑y:Fin b→Fin p,∑j:Fin p,|D (typedWord x (Fin.cons j y))|) := by
    unfold tensorMass;apply Finset.sum_congr rfl;intro x _
    rw [sum_cons,Finset.sum_comm]
  have index2 : tensorMass F (a+2) b=∑i:Fin p,∑j:Fin p,∑x:Fin a→Fin p,∑y:Fin b→Fin p,N x y j i := by
    unfold tensorMass
    rw [sum_cons]
    apply Finset.sum_congr rfl;intro i _
    rw [sum_cons]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum] at all
  rw [index0,index2,←reidx]
  exact all

/-- Gaussian rectangle sum of all location-scale partial derivatives of
specified orders. Every probability and derivative refers to the original
Gram-factor Gaussian reference of the manuscript. -/
theorem gaussianBoundary_mixed_localized {p:ℕ} (hp:0<p) (A H:Matrix (Fin p) (Fin p) ℝ)
    (sym:∀i j,H i j=H j i) (inv:H*(A*A.transpose)=1) {l:ℝ} (hl:0<l)
    (lo:∀x:Vec p,l*qsize x≤GaussianOrthant.bil H x x) (corr:∀i j,|(A*A.transpose) i j|≤1)
    {κ:ℝ} (hk:0<κ) (sp:∀z:Fin p→ℝ, κ*(∑i,(z i)^2)≤dotProduct z ((A*A.transpose).mulVec z))
    (I:Fin p→Set ℝ) (hi:∀j,MeasurableSet (I j)) (a b:ℕ) :
    let F:=gaussianBoundary A (Set.univ.pi I)
    let C:=max 1 ((sqrt κ*safeRadius (1+log p))⁻¹)
    tensorMass F a b ≤ (sqrt (F 0)*exp 4)*((a+2*b).factorial:ℝ)*C^(a+2*b) := by
  intro F C
  apply close_scale_recursion (tensorMass F) (by positivity) (le_max_left ..) _ _ a b
  · intro j
    have h:=gaussianBoundary_translation_bound hp A hk sp I hi j
    have L : tensorMass F j 0 =∑x:Fin j→Fin p,|evalWord F ((List.ofFn x).map Sum.inl) 0| := by
      simp [tensorMass,typedWord]
    rw [L]
    change _≤(j.factorial:ℝ)*((sqrt κ*safeRadius (1+log p))⁻¹)^j*(sqrt (F 0)*exp 4) at h
    apply h.trans
    have po : 0≤(sqrt κ*safeRadius (1+log p))⁻¹ := by unfold safeRadius;positivity
    have v:=pow_le_pow_left₀ po (le_max_right 1 _) j
    nlinarith [mul_le_mul_of_nonneg_left v (show 0≤(sqrt (F 0)*exp 4)*(j.factorial:ℝ) by positivity)]
  · exact mixed_mass_recursion A H sym inv hl lo corr (MeasurableSet.univ_pi hi)

end SelfNormalized.GrowingGaussian
