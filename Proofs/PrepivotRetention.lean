import PrepivotIsolated

/-! A finite comparison for the two empirical resampling levels.
The draws in this file are ordered. Distinct row labels are kept distinct
even if their observed row vectors agree. No asymptotic approximation to
multinomial counts is used. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open Experiments EmpiricalProbability
variable {n p : ℕ}

def freq (A : Pick n → Prop) : ℝ :=
  (∑ f, if A f then (1:ℝ) else 0) / Fintype.card (Pick n)

lemma freq_card (A : Pick n → Prop) :
    freq A = (Fintype.card {f // A f}:ℝ) / Fintype.card (Pick n) := by
  simp [freq, Finset.sum_boole, Fintype.card_subtype]

lemma freq_mono {A B : Pick n → Prop} (h : ∀ f, A f → B f) : freq A ≤ freq B := by
  unfold freq
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro f _
  split_ifs with a b <;> first | norm_num1; done | exact (b (h f a)).elim

lemma freq_union {A B C : Pick n → Prop} (h : ∀ f, A f → B f ∨ C f) :
    freq A ≤ freq B + freq C := by
  unfold freq
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro f _
  have := h f
  split_ifs <;> first | norm_num1; done | tauto

lemma freq_disjoint {A B C : Pick n → Prop} (d : ∀ f, A f → ¬ B f)
    (h : ∀ f, A f ∨ B f → C f) : freq A + freq B ≤ freq C := by
  unfold freq
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro f _
  have := h f
  have := d f
  split_ifs <;> first | norm_num1; done | tauto

def hits (S : Finset (Fin n)) (f : Pick n) : Prop :=
  ∀ i ∈ S, ∃ k, f k = i

def survives (S : Finset (Fin n)) (f g : Pick n) : Prop :=
  ∀ i ∈ S, (∃ k, f k = i) → ∃ k, f (g k) = i

/-- A draw containing every mark except the designated missing label. -/
def near (S : Finset (Fin n)) (i : Fin n) (g : Pick n) : Prop :=
  hits (S.erase i) g ∧ ∀ k, g k ≠ i

lemma representative (f : Pick n) : ∃ e : Equiv.Perm (Fin n),
    ∀ i, (∃ k, f k = i) → f (e i) = i := by
  choose g hg using (fun i : Set.range f => i.property)
  have inj : Function.Injective g := fun i j h =>
    Subtype.ext ((hg i).symm.trans ((congrArg f h).trans (hg j)))
  let e := Equiv.ofInjective g inj
  refine ⟨e.extendSubtype, fun i hi => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e i hi]
  exact hg ⟨i,hi⟩

lemma freq_perm (A : Pick n → Prop) (e : Equiv.Perm (Fin n)) :
    freq (fun g => A (e ∘ g)) = freq A := by
  let τ : Equiv.Perm (Pick n) := Equiv.arrowCongr (Equiv.refl _) e
  exact congrArg (fun v : ℝ => v / Fintype.card (Pick n))
    (Equiv.sum_comp τ (fun g => if A g then (1:ℝ) else 0))

theorem survival_gap (S : Finset (Fin n)) (f : Pick n) (i : Fin n) (hi : i ∈ S)
    (miss : ∀ k, f k ≠ i) :
    freq (hits S) + freq (near S i) ≤ freq (survives S f) := by
  obtain ⟨e,h⟩ := representative f
  rw [←freq_perm (survives S f) e]
  refine freq_disjoint ?_ ?_
  · intro g hg hng
    obtain ⟨k,hk⟩ := hg i hi
    exact hng.2 k hk
  intro g hg j hj hr
  have eji : j ≠ i := by
    obtain ⟨k,hk⟩ := hr
    exact fun hj => miss k (hk.trans hj)
  obtain ⟨k,hk⟩ := hg.elim (fun a => a j hj)
    (fun b => b.1 j (Finset.mem_erase.mpr ⟨eji,hj⟩))
  exact ⟨k,by simp [hk,h j hr]⟩

/-- Place the required labels at distinct positions and fill every other
position from the complement of S. Both choices are recoverable. -/
theorem count_near (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    (n-S.card)^n ≤ Fintype.card {g // near S i g} := by
  let T := S.erase i
  let U := {k : Fin n // k ∉ S}
  let d := n - T.card
  let Z := (↥T ↪ Fin n) × (Fin d → U)
  have small : T.card ≤ S.card := Finset.card_erase_le
  have sn : S.card ≤ n := by simpa using S.card_le_univ
  have hc : (n-S.card)^n ≤ Fintype.card Z := by
    have cu : Fintype.card U = n - S.card := by
      rw [show Fintype.card U = _ from Fintype.card_subtype_compl (fun k : Fin n => k ∈ S),
        Fintype.card_fin,Fintype.card_coe]
    simp only [Z,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fun,
      Fintype.card_fin,Fintype.card_coe,cu]
    calc
      _ = (n-S.card)^T.card * (n-S.card)^d := by
        rw [←pow_add, show T.card + d = n by unfold d; omega]
      _ ≤ _ := Nat.mul_le_mul_right _ ((Nat.pow_le_pow_left (by omega) _).trans
          (Nat.pow_sub_le_descFactorial n T.card))
  let pos (e : ↥T ↪ Fin n) : (↥T ⊕ Fin d) ≃ Fin n :=
    (Equiv.sumCongr e.toEquivRange
      (Fintype.equivOfCardEq (α := Fin d) (β := {x // x ∉ Set.range e}) (by
        rw [Fintype.card_subtype_compl (fun k => k ∈ Set.range e),
          ← Fintype.card_congr e.toEquivRange,Fintype.card_coe,Fintype.card_fin,Fintype.card_fin]
        ))).trans (Equiv.sumCompl (fun k => k ∈ Set.range e))
  have pl (e : ↥T ↪ Fin n) (j : ↥T) : pos e (.inl j) = e j := by simp [pos]
  let code (z : Z) (k : Fin n) : Fin n :=
    Sum.elim (fun j : ↥T => j.val) (fun a => (z.2 a).val) ((pos z.1).symm k)
  have cl (z : Z) (j : ↥T) : code z (z.1 j) = j.val := by
    unfold code
    rw [←pl z.1 j,Equiv.symm_apply_apply]
    rfl
  have cr (z : Z) (k : Fin d) : code z (pos z.1 (.inr k)) = (z.2 k).val := by
    simp [code]
  have ch (z : Z) : near S i (code z) := by
    constructor
    · intro j hj
      exact ⟨_,cl z ⟨j,hj⟩⟩
    · intro k
      obtain ⟨j,rfl⟩ := (pos z.1).surjective k
      cases j with
      | inl j => rw [pl,cl]; exact (Finset.mem_erase.mp j.property).1
      | inr j =>
        rw [cr]
        exact fun h => (z.2 j).property (h.symm ▸ hi)
  refine hc.trans (Fintype.card_le_of_injective (fun z => (⟨code z,ch z⟩ :
      {g // near S i g})) ?_)
  rintro ⟨e,v⟩ ⟨e',w⟩ eq
  have same : code (e,v) = code (e',w) := congrArg Subtype.val eq
  have sameE : e = e' := by
    ext j
    obtain ⟨k,hk⟩ := (pos e').surjective (e j)
    have hh : code (e',w) (pos e' k) = j.val := by rw [hk,←same]; exact cl (e,v) j
    cases k with
    | inl k =>
      rw [pl] at hk hh
      have kj : k = j := Subtype.ext ((cl (e',w) k).symm.trans hh)
      subst k; rw [hk]
    | inr k =>
      have kj := (cr (e',w) k).symm.trans hh
      apply False.elim
      apply (w k).property
      rw [show (w k).val = j.val from kj]
      exact (Finset.mem_erase.mp j.property).2
  subst e'
  congr 1
  funext k
  apply Subtype.ext
  exact ((cr (e,v) k).symm.trans ((congrFun same _).trans (cr (e,w) k)))

lemma near_lower [NeZero n] (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S)
    (hS : 2*S.card ≤ n) : Real.exp (-2*(S.card:ℝ)) ≤ freq (near S i) := by
  have hp : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have sn : S.card ≤ n := by omega
  have st : (2:ℝ)*S.card ≤ n := by exact_mod_cast hS
  rw [freq_card,show Fintype.card (Pick n) = n^n by simp [Pick,Fintype.card_fun],
    Nat.cast_pow]
  calc
    _ = (Real.exp (-(2*S.card/n)))^n := by
      rw [←Real.exp_nat_mul]
      congr 1
      field_simp
      ring
    _ ≤ (((n:ℝ)-S.card)/n)^n := by
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      have h := Real.add_one_le_exp (2*(S.card:ℝ)/n)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h (div_nonneg (show 0 ≤ (n:ℝ)-S.card by linarith) hp.le))
      field_simp
      apply (le_div_iff₀ (mul_pos hp hp)).2
      nlinarith [mul_nonneg (show (0:ℝ) ≤ S.card by positivity) (sub_nonneg.mpr st)]
    _ ≤ _ := by
      rw [div_pow,←Nat.cast_sub sn]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact_mod_cast count_near S i hi

theorem relabel_bound [NeZero n] (S : Finset (Fin n)) (hS : 2*S.card ≤ n)
    (f : Pick n) (hf : ¬ hits S f) :
    freq (hits S) + Real.exp (-2*(S.card:ℝ)) ≤ freq (survives S f) := by
  unfold hits at hf
  push_neg at hf
  obtain ⟨i,hi,miss⟩ := hf
  exact (add_le_add le_rfl (near_lower S i hi hS)).trans (survival_gap S f i hi miss)

end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.relabel_bound
