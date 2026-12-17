import ShortCenterGrowth
/-! The uncorrected alternating sum is the recursively compensated sum plus
a linear correction with admissible growth. No assumption on row independence
or moments is needed for this pointwise identity. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def plain (J : Jet r p) (x : Rows r p) (T S : Finset (Fin r)) :=
  ∑ V ∈ T.powerset, (-1:ℝ)^(T.card-V.card) * J [] (S ∪ V) x

theorem plain_insert (J : Jet r p) (x : Rows r p) (T S : Finset (Fin r))
    (i : Fin r) (hi : i ∉ T) :
    plain J x (insert i T) S = plain J x T (insert i S) - plain J x T S := by
  unfold plain
  rw [card_insert_of_not_mem hi,sum_powerset_insert hi,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro V hv
  have sub := mem_powerset.mp hv
  have iv : i ∉ V := fun h => hi (sub h)
  have le := card_le_card sub
  have e : S ∪ insert i V = insert i S ∪ V := by ext; simp
  rw [card_insert_of_not_mem iv,e,show T.card+1-V.card=T.card-V.card+1 by omega,
    show T.card+1-(V.card+1)=T.card-V.card by omega,pow_succ]
  ring

theorem plain_walk {J : Jet (r+1) p} (b : Bounded J) (h : ℝ) (I : List (Fin (r+1)))
    (nd : I.Nodup) (S : Finset (Fin (r+1))) (sep : ∀ i ∈ I, i ∉ S) :
    Centered (fun x => plain J x I.toFinset S - walk J h x I [] S) := by
  induction I generalizing S with
  | nil =>
    simpa [plain,walk] using (Centered.zero (r:=r) (p:=p))
  | cons i I ih =>
    obtain ⟨ni,nd'⟩ := List.nodup_cons.mp nd
    have away : i ∉ S := sep i (List.mem_cons_self ..)
    have tail : ∀ j ∈ I, j ∉ S := fun j hj => sep j (List.mem_cons_of_mem i hj)
    have both : ∀ j ∈ I, j ∉ insert i S := by
      intro j hj
      exact fun k => (mem_insert.mp k).elim (fun eq => ni (eq ▸ hj)) (tail j hj)
    have corr (l : Fin p) : Centered (fun x => x i l * walk J h x I [(i,l)] S) := by
      apply Centered.linear i l (f:=fun x => walk J h x I [(i,l)] S)
        (walk_measurable b h I [(i,l)] S) (walk_growth b h I nd' [(i,l)] S)
      intro x y eq
      exact walk_congr b h I [(i,l)] S x y
        (fun j hj => eq j (fun e => ni (e ▸ hj)))
        (fun j hj => eq j (fun e => away (e ▸ hj)))
    have c := (Centered.sum univ _ (fun l _ => corr l)).mul h
    have t := ((ih nd' (insert i S) both).sub (ih nd' S tail)).add c
    convert t using 1
    funext x
    rw [List.toFinset_cons,plain_insert _ _ _ _ _ (by simpa using ni),walk]
    ring

theorem correction {J : Jet (r+1) p} (b : Bounded J) (n : ℕ) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (match0 : ∀ S x, J [] S x = selected A B n S (clip n x)) :
    ∃ a : Correction p r,
      (∀ i l, Measurable (a i l) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |a i l x| ≤ L * weight x ^ 2) ∧
      (fun x => alternating A B n x - adjust a x) = normalized J n := by
  have cent := plain_walk b (stepSize n) univ.toList (nodup_toList _) ∅ (by simp)
  rw [Finset.toList_toFinset] at cent
  obtain ⟨a,ha,eq⟩ := cent.mul (n.choose (r+1):ℝ)
  refine ⟨a,ha,?_⟩
  funext x
  rw [eq]
  dsimp only
  rw [normalized,alternating,plain]
  simp only [card_univ,Fintype.card_fin,empty_union,match0,term]
  ring

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.correction
