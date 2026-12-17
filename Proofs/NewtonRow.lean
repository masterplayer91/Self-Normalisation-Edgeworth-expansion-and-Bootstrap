import Self_Normalized_Bootstrap
open Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.BootstrapInterpolation

/-- Forward difference in the count of population rows in a mixed experiment. -/
def delta (a : ℕ → ℝ) : ℕ → ℝ := fun m => a (m+1)-a m

def diffs (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => a
  | k+1 => diffs (delta a) k

def jet (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  ∑ j ∈ range k, (n.choose j : ℝ) * diffs a j 0

theorem jet_step (a : ℕ → ℝ) (n k : ℕ) :
    jet a (n+1) (k+1)=jet a n (k+1)+jet (delta a) n k := by
  unfold jet
  rw [Finset.sum_range_succ' (n:=k),Finset.sum_range_succ' (n:=k)]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.choose_succ_succ',
    Nat.cast_add,add_mul, Finset.sum_add_distrib, diffs]
  ring

/-- Every probability experiment may supply a different array for every n.
Only forward differences inside the actual sample are used in the error. -/
theorem taylor_bound (n k : ℕ) (a : ℕ → ℝ) {ε:ℝ} (he:0≤ε)
    (hd:∀ m, m+k≤n → |diffs a k m|≤ε) :
    |a n-jet a n k|≤(n.choose k:ℝ)*ε := by
  induction n generalizing k a with
  | zero =>
    cases k with
    | zero => simpa [jet,diffs] using hd 0 (by omega)
    | succ k =>
      unfold jet
      rw [sum_range_succ']
      simp [Nat.choose_zero_succ,diffs]
  | succ n ih =>
    cases k with
    | zero => simpa [jet,diffs] using hd (n+1) (by omega)
    | succ k =>
      have f:=ih (k+1) a (fun m h=>hd m (by omega))
      have g:=ih k (delta a) (fun m h=>hd m (by omega))
      rw [jet_step,Nat.choose_succ_succ',Nat.cast_add]
      calc
        _ = |(a n-jet a n (k+1)) + (delta a n-jet (delta a) n k)| := by congr 1;unfold delta;ring
        _ ≤ _ := abs_add_le _ _
        _ ≤ (n.choose k+n.choose (k+1):ℝ)*ε := by push_cast; linarith only [f,g]

/-- The k-th integrated row difference is an alternating sum of actual mixed
experiment probabilities, with the exact binomial coefficients. -/
theorem diff_shift (a:ℕ → ℝ) (k m:ℕ) :
    diffs a (k+1) m=diffs a k (m+1)-diffs a k m := by
  induction k generalizing a m with
  | zero => rfl
  | succ k ih => exact ih (delta a) m

/-- The all-Gaussian, one-replacement, and quadratic-replacement coefficients
can all be extracted from the same single mixed-experiment map. -/
theorem second_difference (a : ℕ → ℝ) (m:ℕ) :
  diffs a 2 m=a (m+2)-2*a (m+1)+a m:=by
  simp [diffs,delta];ring
end SelfNormalized.BootstrapInterpolation
#print axioms SelfNormalized.BootstrapInterpolation.taylor_bound
