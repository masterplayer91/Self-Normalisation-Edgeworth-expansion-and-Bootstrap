import SelfNormalized.Section832Adaptive
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {u : ℕ → ℝ} {d : ι → ℝ} {G : Finset ι → ℝ}

/-- A column can enter a k-fold intersection only if its individual
budget is small enough at order k. Singletons get a separate fallback. -/
def screen (u : ℕ → ℝ) (d : ι → ℝ) (S : Finset ι) (k : ℕ) :=
  S.filter fun j => k ≤ 1 ∨ u k * d j ≤ 1
def admissible (u : ℕ → ℝ) (d : ι → ℝ) (J : Finset ι) : Prop :=
  ∀ j ∈ J, u J.card * d j ≤ 1
def toll (u : ℕ → ℝ) (d : ι → ℝ) (G : Finset ι → ℝ) (J : Finset ι) :=
  (u (J.card+1) * (∑ j ∈ J, d j)) * G J

theorem screen_nested (hu : Monotone u) (dn : ∀ j, 0 ≤ d j)
    (S : Finset ι) (k : ℕ) : screen u d S (k+1) ⊆ screen u d S k := by
  intro j h
  obtain ⟨js,a⟩ := mem_filter.mp h
  refine mem_filter.mpr ⟨js,?_⟩
  rcases a with l|l
  · exact Or.inl (by omega)
  · exact Or.inr ((mul_le_mul_of_nonneg_right (hu (Nat.le_succ k)) (dn _)).trans l)

theorem toll_nn (un : ∀ k, 0 ≤ u k) (dn : ∀ j, 0 ≤ d j) (gn : ∀ J, 0 ≤ G J)
    (J : Finset ι) : 0 ≤ toll u d G J :=
  mul_nonneg (mul_nonneg (un _) (sum_nonneg fun j _ => dn j)) (gn _)

theorem toll_ge (un : ∀ k, 0 ≤ u k) (dn : ∀ j, 0 ≤ d j) (gn : ∀ J, 0 ≤ G J)
    {J : Finset ι} {j : ι} (h : j ∈ J) (v : 1 ≤ u (J.card+1) * d j) :
    G J ≤ toll u d G J := by
  exact le_mul_of_one_le_left (gn J) (v.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f:=d) (fun i _ => dn i) h) (un _)))

theorem lost_bound (un : ∀ k, 0 ≤ u k) (dn : ∀ j, 0 ≤ d j) (gn : ∀ J, 0 ≤ G J)
    (gf : ∀ J ⊆ S, |f J| ≤ G J) (k : ℕ) :
    lost f S (screen u d S (k+1)) k ≤ layer (toll u d G) S k := by
  apply sum_le_sum
  intro J hJ
  obtain ⟨js,card⟩ := mem_powersetCard.mp hJ
  split_ifs with h
  · exact toll_nn un dn gn J
  · have ex : ∃ j ∈ J, ¬ j ∈ screen u d S (k+1) := by
      by_contra! no
      exact h (fun _ hj => no _ hj)
    obtain ⟨j,hj,z⟩ := ex
    refine (gf J js).trans (toll_ge un dn gn hj ?_)
    rw [card]
    exact le_of_not_gt (fun c => z (mem_filter.mpr ⟨js hj,Or.inr c.le⟩))

theorem screened_tests (hw : ∀ J, 0 ≤ w J) (hu : Monotone u) (un : ∀ k, 0 ≤ u k)
    (dn : ∀ j, 0 ≤ d j) (gn : ∀ J, 0 ≤ G J) (gf : ∀ J ⊆ S, |f J| ≤ G J)
    (one : ∀ J ⊆ S, J.card=1 → ¬admissible u d J → joint w J ≤ G J)
    (en : ∀ J, 0 ≤ e J) {k : ℕ}
    (test : ∀ J ⊆ S, J.card=k → admissible u d J → |joint w J-f J| ≤ e J) :
    tested w f (fun J => e J + 2*toll u d G J) (screen u d S k) k := by
  intro J hJ
  obtain ⟨js,card⟩ := mem_powersetCard.mp hJ
  have sub : J ⊆ S := js.trans (filter_subset ..)
  by_cases g : admissible u d J
  · exact (test J sub card g).trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (toll_nn un dn gn J)))
  have bad := g
  unfold admissible at bad
  push_neg at bad
  obtain ⟨j,hj,l⟩ := bad
  have sm : k ≤ 1 := (mem_filter.mp (js hj)).2.resolve_right (by rw [← card]; exact not_le.mpr l)
  have sz : J.card=1 := by have := card_pos.mpr (show J.Nonempty from ⟨j,hj⟩); omega
  have a := toll_ge un dn gn hj (l.le.trans
    (mul_le_mul_of_nonneg_right (hu (Nat.le_succ _)) (dn j)))
  refine (abs_sub ..).trans ?_
  rw [abs_of_nonneg (joint_nn hw J)]
  dsimp only
  linarith only [en J, one J sub sz g, gf J sub, a]
#print axioms screened_tests

end OrdinaryWildThreeHalves.AdaptiveSieve
