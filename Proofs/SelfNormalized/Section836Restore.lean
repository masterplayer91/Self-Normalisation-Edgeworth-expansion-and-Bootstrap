import SelfNormalized.Section832Rate
open MeasureTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {S : Finset ι}
variable {u : ℕ → ℝ} {f g w : Finset ι → ℝ} {d : ι → ℝ}

theorem signed_distance (dom : ∀ J ⊆ S, J.card ≤ m → |f J - g J| ≤ w J) :
    |partialSum f S m - partialSum g S m| ≤
      ∑ i ∈ range (m+1), layer w S i := by
  unfold partialSum
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro i hi
  rw [←mul_sub,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  unfold layer
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
  intro J hj
  obtain ⟨h₀,h₁⟩ := mem_powersetCard.mp hj
  exact dom J h₀ (by rw [h₁];exact Nat.le_of_lt_succ (mem_range.mp hi))

def restrictSign (S : Finset ι) (f : Finset ι → ℝ) (J : Finset ι) :=
  if J ⊆ S then f J else 0

theorem partial_restrict (S : Finset ι) (f : Finset ι → ℝ) (m : ℕ) :
    partialSum (restrictSign S f) univ m = partialSum f S m := by
  apply sum_congr rfl
  intro i _
  have eq : (univ.powersetCard i).filter (fun J : Finset ι => J ⊆ S) = S.powersetCard i := by
    ext J
    simp only [mem_filter,mem_powersetCard,subset_univ,true_and,and_comm]
  unfold layer restrictSign
  rw [←sum_filter,eq]

/-- Restore only the lost signed terms. No bound for omitted tangent events
is used in this step. -/
theorem restore (un : ∀ q, 0 ≤ u q) (dn : ∀ j, 0 ≤ d j) (wn : ∀ J, 0 ≤ w J)
    (lost : ∀ J, J.card ≤ m → ¬ J ⊆ S → |f J| ≤ toll u d w J) :
    |partialSum f S m - partialSum f univ m| ≤ ∑ j, coeff u w j * d j := by
  rw [←partial_restrict]
  refine le_trans (signed_distance (w:=toll u d w) ?_) (all_tolls un dn wn univ m)
  intro J _ le
  unfold restrictSign
  split_ifs with js
  · rw [sub_self,abs_zero];exact toll_nn un dn wn J
  rw [zero_sub,abs_neg]
  exact lost J le js

theorem missing_bill {J : Finset ι}
    (dn : ∀ j, 0 ≤ d j) (wn : 0 ≤ w J)
    (failed : ∀ j, j ∉ S → 1 < u 1*d j)
    (hm : Monotone u) (bad : ¬J ⊆ S)
    (major : |f J| ≤ (1+∑ j ∈ J,d j)*w J)
    (one : 1 ≤ u 1) :
    |f J| ≤ toll u d (fun T => 2*w T) J := by
  obtain ⟨j,hj,out⟩ := not_subset.mp bad
  have tot : d j ≤ ∑ i ∈ J,d i := single_le_sum (fun i _ => dn i) hj
  have sm := hm (show 1 ≤ J.card+1 by omega)
  have a := (failed _ out).le.trans (mul_le_mul sm tot (dn _) (zero_le_one.trans (one.trans sm)))
  have b := le_mul_of_one_le_left ((dn _).trans tot) (one.trans sm)
  unfold toll
  exact major.trans ((mul_le_mul_of_nonneg_right
    (show 1+∑ i ∈ J,d i ≤ 2*(u (J.card+1)*(∑ i ∈ J,d i)) by linarith only [a,b]) wn).trans_eq
    (by ring))

#print axioms restore
end OrdinaryWildThreeHalves.Calibration.Endpoints
