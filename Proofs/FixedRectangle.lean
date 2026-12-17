import DeletionGeometry
noncomputable section
namespace SelfNormalized.FixedRectangle
open Specification Experiments MeasureTheory PopulationAssembly FaceDeletion ExitSectors Set Finset Filter
open scoped Topology BigOperators

def tail (sg strict:Bool)(t:ℝ):Set ℝ:={x|WildFourier.face strict t (signed sg x)}
def simple (S:Set ℝ):Prop:=S=Set.univ ∨ ∃sg strict t,0≤t ∧ S=tail sg strict t

theorem mtail (b s:Bool)(t:ℝ):MeasurableSet (tail b s t):=by
  cases b <;> cases s <;> unfold tail WildFourier.face signed <;> simp only [if_true,if_false,Bool.false_eq_true,↓reduceIte] <;> (first | apply measurableSet_lt | apply measurableSet_le) <;> fun_prop

private theorem tail_neg (b s:Bool) (t:ℝ):tail b s t=(tail (!b) (!s) (-t))ᶜ:=by
  ext x;cases b <;> cases s <;> simp [tail,WildFourier.face,signed] <;> constructor <;> intro h <;> linarith

private theorem updateMass {p} (I:Fin p→Set ℝ)(j:Fin p)(S:Set ℝ):
    box (Function.update I j S)=box (Function.update I j Set.univ) ∩ (fun x:Vec p=>x j)⁻¹' S:=by
  classical
  ext x
  change (∀i,x i∈Function.update I j S i) ↔ (∀i,x i∈Function.update I j Set.univ i) ∧ x j∈S
  constructor
  · intro h;refine ⟨fun i=>?_,by simpa using h j⟩
    by_cases eq:i=j
    · subst i;simp
    · simpa [Function.update_of_ne eq] using h i
  · rintro ⟨h,a⟩ i;by_cases eq:i=j
    · subst i;simpa using a
    · simpa [Function.update_of_ne eq] using h i

def d {p}(U V:Measure (Vec p)) (X:Set (Vec p)):=U.real X-V.real X

private theorem signed_compl {p} (U V:Measure (Vec p)) [IsFiniteMeasure U] [IsFiniteMeasure V]
    (B F:Set (Vec p))(mf:MeasurableSet F):d U V (B∩Fᶜ)=d U V B-d U V (B∩F):=by
  have a:=measureReal_inter_add_diff (μ:=U) (s:=B) mf
  have b:=measureReal_inter_add_diff (μ:=V) (s:=B) mf
  dsimp [d];change U.real (B\F)-V.real (B\F)=_;linarith

theorem bounded {p} (U V:Measure (Vec p)) [IsFiniteMeasure U] [IsFiniteMeasure V]
    {E:ℝ} (horth:∀I:Fin p→Set ℝ,(∀j,simple (I j))→|d U V (box I)|≤E):
    ∀(J:Finset (Fin p))(I:Fin p→Set ℝ),
       (∀j∈J,(I j).OrdConnected ∧ BddBelow (I j) ∧ BddAbove (I j)) →
       (∀j∉J,simple (I j))→|d U V (box I)|≤5^J.card*E:=by
  classical
  intro J;induction J using Finset.induction_on with
  | empty=>intro I _ h;simpa using horth I (by simpa using h)
  | insert j J no ih=>
    intro I hb hs
    obtain ⟨ord,lo,hi⟩:=hb j (mem_insert_self ..)
    obtain ⟨e⟩:=exists_ends ord lo hi
    let B:=box (Function.update I j Set.univ)
    let v:Vec p→ℝ:=fun x=>x j
    let r:=5^J.card*E
    have step (S:Set ℝ)(h:simple S):|d U V (B∩v⁻¹' S)|≤r:=by
      rw [←updateMass];apply ih
      · intro i hi;have ij:i≠j:=fun eq=>no (eq ▸ hi)
        simpa [Function.update_of_ne ij] using hb i (mem_insert_of_mem hi)
      · intro i ni;by_cases ij:i=j
        · subst i;simpa using h
        · simpa [Function.update_of_ne ij] using hs i (by simp [ij,ni])
    have plain:|d U V B|≤r:=by simpa using step Set.univ (Or.inl rfl)
    have rp:0≤r:=(abs_nonneg _).trans plain
    have face (b s:Bool)(t:ℝ):|d U V (B∩v⁻¹' tail b s t)|≤2*r:=by
      by_cases neg:t<0
      · have h:=step (tail (!b) (!s) (-t)) (Or.inr ⟨_,_,_,by linarith,rfl⟩)
        rw [tail_neg b s t,Set.preimage_compl,signed_compl U V B _ ((mtail ..).preimage (measurable_pi_apply _))]
        exact (abs_sub _ _).trans (by linarith)
      · exact (step _ (Or.inr ⟨_,_,_,le_of_not_gt neg,rfl⟩)).trans (by linarith)
    let F:=v⁻¹' tail true e.loStrict (-e.lo)
    let G:=v⁻¹' tail false e.hiStrict e.hi
    have dis:Disjoint F G:=Set.disjoint_left.mpr (fun x a b=>e.separate (v x) ⟨a,b⟩)
    have mF:MeasurableSet F:=(mtail ..).preimage (measurable_pi_apply _)
    have mG:MeasurableSet G:=(mtail ..).preimage (measurable_pi_apply _)
    have rep:box I=B∩(F∪G)ᶜ:=by
      have same:Function.update I j (I j)=I:=Function.update_eq_self j I
      calc box I = box (Function.update I j (I j)) := congrArg box same.symm
           _ = B∩v⁻¹' I j := updateMass ..
           _ = _ := by
             congr 1;ext x;change v x∈I j ↔ ¬(_ ∨ _)
             simpa only [not_not] using not_congr (e.outside (v x))
    have mB:MeasurableSet B:=by
      unfold B box;rw [Set.setOf_forall];apply MeasurableSet.iInter;intro i
      apply (measurable_pi_apply i)
      by_cases ij:i=j
      · subst i;simpa using MeasurableSet.univ
      · rw [Function.update_of_ne ij]
        by_cases mem:i∈J
        · exact (hb i (mem_insert_of_mem mem)).1.measurableSet
        · rcases hs i (by simp [ij,mem]) with eq|⟨b,s,t,_,eq⟩
          · rw [eq];exact MeasurableSet.univ
          · rw [eq];exact mtail ..
    have sum (μ:Measure (Vec p)) [IsFiniteMeasure μ]:
        μ.real (B∩(F∪G))=μ.real (B∩F)+μ.real (B∩G):=by
      rw [Set.inter_union_distrib_left,measureReal_union (μ:=μ) (dis.mono Set.inter_subset_right Set.inter_subset_right) (mB.inter mG)]
    rw [rep,signed_compl U V B _ (mF.union mG)]
    have eq:d U V (B∩(F∪G))=d U V (B∩F)+d U V (B∩G):=by unfold d;rw [sum U,sum V];ring
    have f:=face true e.loStrict (-e.lo)
    have g:=face false e.hiStrict e.hi
    change |d U V (B∩F)|≤2*r at f
    change |d U V (B∩G)|≤2*r at g
    rw [eq,card_insert_of_not_mem no,pow_succ]
    have :=(abs_sub (d U V B) (d U V (B∩F)+d U V (B∩G))).trans
      (add_le_add_left (abs_add_le _ _) _)
    change _≤5^J.card*5*E
    dsimp only [r] at *;nlinarith only [this,plain,f,g]

end SelfNormalized.FixedRectangle
