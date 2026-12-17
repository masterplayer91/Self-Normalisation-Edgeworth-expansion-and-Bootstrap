import SelfNormalized.Section832Screen
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {u : ℕ → ℝ} {d : ι → ℝ} {G : Finset ι → ℝ}

/-- A single sum of error budgets, including the cost of stopping a
branch before a failing test. No untested intersection above the
first level needs a probability estimate. -/
theorem screened (hw : ∀ J, 0 ≤ w J) (hu : Monotone u) (un : ∀ k, 0 ≤ u k)
    (dn : ∀ j, 0 ≤ d j) (gn : ∀ J, 0 ≤ G J) (gf : ∀ J ⊆ S, |f J| ≤ G J)
    (one : ∀ J ⊆ S, J.card=1 → ¬admissible u d J → joint w J ≤ G J)
    (en : ∀ J, 0 ≤ e J) (m : ℕ) (mp : 1 ≤ m)
    (test : ∀ J ⊆ S, J.card≤m → admissible u d J → |joint w J-f J| ≤ e J) :
    |avoid w S - partialSum f S m| ≤
      layer G S m + 2 * ∑ k ∈ range (m+1), layer (fun J => e J + 3*toll u d G J) S k := by
  let E := fun J => e J + 2*toll u d G J
  have en' (J) : 0 ≤ E J := add_nonneg (en _) (mul_nonneg (by norm_num) (toll_nn un dn gn J))
  have h (k : ℕ) (km : k ≤ m) : tested w f E (screen u d S k) k :=
    screened_tests hw hu un dn gn gf one en (fun J js eq => test J js (eq.trans_le km))
  have z : screen u d S 0 = S := by simp [screen]
  have o : screen u d S 1 = S := by simp [screen]
  refine (adaptive hw en' (screen_nested hu dn S) z o m mp h).trans (add_le_add ?_ ?_)
  · exact sum_le_sum fun J hJ => gf J (mem_powersetCard.mp hJ).1
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply sum_le_sum
  intro k _
  refine (add_le_add (le_refl (layer E S k)) (lost_bound un dn gn gf k)).trans ?_
  unfold layer
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro J _
  unfold E
  exact le_of_eq (by ring)

theorem marked (hw : ∀ J, 0 ≤ w J) (hu : Monotone u) (un : ∀ k, 0 ≤ u k)
    (dn : ∀ j, 0 ≤ d j) (gn : ∀ J, 0 ≤ G J) (gf : ∀ J ⊆ S, |f J| ≤ G J)
    (one : ∀ J ⊆ S, J.card=1 → ¬admissible u d J → joint w J ≤ G J)
    (m : ℕ) (mp : 1 ≤ m)
    (test : ∀ J ⊆ S, J.card≤m → admissible u d J → |joint w J-f J| ≤ toll u d G J) :
    |avoid w S - partialSum f S m| ≤
      layer G S m + 8 * ∑ k ∈ range (m+1), layer (toll u d G) S k := by
  refine (screened hw hu un dn gn gf one (toll_nn un dn gn) m mp test).trans_eq ?_
  congr 1
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  unfold layer
  rw [mul_sum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring
#print axioms marked

end OrdinaryWildThreeHalves.AdaptiveSieve
