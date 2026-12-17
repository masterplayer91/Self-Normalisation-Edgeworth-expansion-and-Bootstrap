import SelfNormalized.Section832Loss
open Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve
variable {ι : Type*} [DecidableEq ι] [Fintype ι]
variable {w f e : Finset ι → ℝ} {S T : Finset ι}
set_option maxHeartbeats 1000000

variable {A : ℕ → Finset ι}

theorem lost_mono (f : Finset ι → ℝ) (S : Finset ι) {V W : Finset ι}
    (h : V ⊆ W) (k : ℕ) : lost f S W k ≤ lost f S V k := by
  apply sum_le_sum
  intro J _
  split_ifs with a b b
  · exact le_rfl
  · exact abs_nonneg _
  · exact (a (b.trans h)).elim
  · exact le_rfl

def debit (f e : Finset ι → ℝ) (S : Finset ι) (A : ℕ → Finset ι) (k : ℕ) :=
  layer e S k + lost f S (A (k+1)) k

def gap (w f : Finset ι → ℝ) (S : Finset ι) (A : ℕ → Finset ι) (k : ℕ) :=
  partialSum f S k - avoid w S - (-1:ℝ)^k*remMass w (A k) k

theorem shift_gap (w f : Finset ι → ℝ) (S : Finset ι) (A : ℕ → Finset ι) (k : ℕ) :
    gap w f S A (k+1) = gap w f S A k + (-1:ℝ)^k *
      ((layer (joint w) (A (k+1)) (k+1)-layer f S (k+1)) +
        (remMass w (A k) k - remMass w (A (k+1)) k)) := by
  unfold gap partialSum
  rw [sum_range_succ, ← rem_add, pow_succ]
  ring

theorem iterate (hw : ∀ J, 0 ≤ w J) (en : ∀ J, 0 ≤ e J)
    (ha : ∀ k, A (k+1) ⊆ A k) (hS : A 0 = S) (h1 : A 1 = S)
    (m : ℕ) (t : ∀ k ≤ m, tested w f e (A k) k) :
    |gap w f S A m| + debit f e S A m ≤ 2 * ∑ k ∈ range (m+1), debit f e S A k := by
  have sub (k : ℕ) : A k ⊆ S := by
    induction k with
    | zero => rw [hS]
    | succ k ih => exact (ha k).trans ih
  have diff (k : ℕ) (h : tested w f e (A k) k) :
      |layer (joint w) (A k) k - layer f S k| ≤ debit f e S A k :=
    (h.compare en (sub k)).trans (add_le_add le_rfl (lost_mono f S (ha k) k))
  induction m with
  | zero =>
    have d := diff 0 (t 0 le_rfl)
    rw [hS, ← rem_init, abs_sub_comm] at d
    have eq : gap w f S A 0 = layer f S 0 - (avoid w S + remMass w S 0) := by
      simp [gap,partialSum,hS,sub_add_eq_sub_sub]
    rw [eq, sum_range_one]
    linarith only [d]
  | succ k ih =>
    have u := ih (fun i hi => t i (by omega))
    have v := diff (k+1) (t (k+1) le_rfl)
    have z : |remMass w (A k) k - remMass w (A (k+1)) k| ≤ debit f e S A k :=
      (t k (by omega)).change hw en (sub k) (ha k) (by rintro rfl;exact hS.trans h1.symm)
    rw [shift_gap,sum_range_succ]
    refine le_trans (add_le_add (abs_add_le ..) le_rfl) ?_
    rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
    have b := (abs_add_le ..).trans (add_le_add v z)
    linarith only [b,u]

/-- Adaptive inclusion–exclusion. The signed target still uses the
full set S. The test for a k-fold intersection uses only A k. -/
theorem adaptive (hw : ∀ J, 0 ≤ w J) (en : ∀ J, 0 ≤ e J)
    (ha : ∀ k, A (k+1) ⊆ A k) (hS : A 0 = S) (h1 : A 1 = S)
    (m : ℕ) (mp : 1 ≤ m) (t : ∀ k ≤ m, tested w f e (A k) k) :
    |avoid w S - partialSum f S m| ≤
      layer (fun J => |f J|) S m + 2 * ∑ k ∈ range (m+1), debit f e S A k := by
  have sub (k : ℕ) : A k ⊆ S := by
    induction k with
    | zero => rw [hS]
    | succ k ih => exact (ha k).trans ih
  have p := iterate hw en ha hS h1 m t
  have b := (t m le_rfl).last hw en (sub m) mp
  have eq : partialSum f S m - avoid w S = gap w f S A m + (-1:ℝ)^m * remMass w (A m) m :=
    (sub_add_cancel _ _).symm
  rw [abs_sub_comm,eq]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_nonneg (rem_nn hw ..)]
  unfold debit at p ⊢
  linarith only [p,b,lost_nn f S (A (m+1)) m]
#print axioms adaptive

end OrdinaryWildThreeHalves.AdaptiveSieve
