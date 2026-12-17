import EndpointRates

/-! Finite differences avoid differentiating a path of probability measures.
The r-th difference replaces r rows by the signed difference of two laws. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Finset Real
open scoped BigOperators

def fd (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => a i
  | r+1, i => fd a r (i+1) - fd a r i

theorem fd_step (a : ℕ → ℝ) (r i : ℕ) :
    fd a (r+1) i = fd (fun t => a (t+1) - a t) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [fd, ih, ih]; rfl

theorem fd_sub (a b : ℕ → ℝ) (r i : ℕ) :
    fd (fun j => a j - b j) r i = fd a r i - fd b r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [fd, ih]; ring

theorem fd_sum (f : ℕ → ℕ → ℝ) (d r i : ℕ) :
    fd (fun j => ∑ k ∈ range d, f k j) r i =
      ∑ k ∈ range d, fd (f k) r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [fd, ih, sum_sub_distrib]

theorem fd_monomial (r : ℕ) (d : ℕ) (hd : d < r) (c : ℝ) (i : ℕ) :
    fd (fun j => (j:ℝ)^d * c) r i = 0 := by
  induction r generalizing d i c with
  | zero => omega
  | succ r ih =>
    have binom : (fun j : ℕ => ((j+1:ℕ):ℝ)^d * c - (j:ℝ)^d * c) =
        fun j : ℕ => ∑ k ∈ range d, (j:ℝ)^k * ((d.choose k:ℝ) * c) := by
      funext j
      rw [Nat.cast_add, Nat.cast_one, add_pow, sum_range_succ, add_mul, sum_mul]
      simp [mul_assoc]
    rw [fd_step, binom, fd_sum (fun k j => (j:ℝ)^k * ((d.choose k:ℝ) * c))]
    apply sum_eq_zero; intro k hk
    exact ih k (by have := mem_range.mp hk; omega) _ _

theorem fd_polynomial (d : ℕ) (c : ℕ → ℝ) (i : ℕ) :
    fd (fun j => ∑ k ∈ range (d+1), (j:ℝ)^k * c k) (d+1) i = 0 := by
  rw [fd_sum (fun k j => (j:ℝ)^k * c k)]
  exact sum_eq_zero fun k hk => fd_monomial _ k (mem_range.mp hk) _ _

/-- Each descent through the difference table costs at most a factor n.
The weights n^r pay for that cost. The maximum order can be larger than n. -/
theorem descend {n m : ℕ} {E : ℝ} (hE : 0 ≤ E) (a : ℕ → ℝ)
    (init : ∀ r, r < m → (n:ℝ)^r * |fd a r 0| ≤ E)
    (last : ∀ i, i+m ≤ n → (n:ℝ)^m * |fd a m i| ≤ E) :
    |a n| ≤ ((m:ℝ)+1)*E := by
  have aux (d r i : ℕ) (hr : r+d=m) (hi : i+r ≤ n) :
      (n:ℝ)^r * |fd a r i| ≤ ((d:ℝ)+1)*E := by
    induction d generalizing r i with
    | zero =>
      simp only [Nat.add_zero] at hr
      subst r; simpa using last i hi
    | succ d ih =>
      let f : ℕ → ℝ := fun t => fd a (r+1) t
      have tel : (∑ j ∈ range i, f j) = fd a r i - fd a r 0 :=
        sum_range_sub (fun j => fd a r j) i
      have bd : (n:ℝ)^r * |∑ j ∈ range i, f j| ≤ ((d:ℝ)+1)*E := by
        by_cases hn : n = 0
        · have h : i = 0 := by omega
          simp [h]; positivity
        have np : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        have inp : (i:ℝ) ≤ n := by exact_mod_cast (show i ≤ n by omega)
        calc
          _ ≤ (n:ℝ)^r * ∑ j ∈ range i, |f j| :=
            mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
          _ = ∑ j ∈ range i, (n:ℝ)^r * |f j| := mul_sum ..
          _ ≤ ∑ _j ∈ range i, ((d:ℝ)+1)*E/n := by
            refine sum_le_sum ?_
            intro j hj
            have hj' := mem_range.mp hj
            apply (le_div_iff₀ np).mpr
            have h := ih (r+1) j (by omega) (by omega)
            rw [pow_succ, mul_right_comm] at h
            exact h
          _ = (i:ℝ)*(((d:ℝ)+1)*E/n) := by simp
          _ ≤ (n:ℝ)*(((d:ℝ)+1)*E/n) := by gcongr
          _ = _ := mul_div_cancel₀ _ np.ne'
      have recA := init r (by omega)
      rw [tel] at bd
      have tri := mul_le_mul_of_nonneg_left (abs_sub_le (fd a r i) (fd a r 0) 0)
        (show 0 ≤ (n:ℝ)^r by positivity)
      rw [sub_zero, sub_zero, mul_add] at tri
      push_cast
      linarith
  simpa [fd] using aux m 0 n (by omega) (by omega)

/-- Comparison with a polynomial path. Only its first m+1 initial differences
are tested. No bound on the approximation error at the right endpoint is assumed. -/
theorem sample_interpolation {n m : ℕ} {E : ℝ} (hE : 0 ≤ E)
    (a g : ℕ → ℝ) (poly : ∀ i, fd g (m+1) i = 0)
    (init : ∀ r, r ≤ m → (n:ℝ)^r * |fd a r 0 - fd g r 0| ≤ E)
    (last : ∀ i, i+(m+1) ≤ n → (n:ℝ)^(m+1) * |fd a (m+1) i| ≤ E) :
    |a n - g n| ≤ ((m:ℝ)+2)*E := by
  have u := descend (n:=n) (m:=m+1) hE (fun i => a i - g i)
    (by intro r hr; rw [fd_sub]; exact init r (by omega))
    (by intro i hi; rw [fd_sub, poly, sub_zero]; exact last i hi)
  push_cast at u
  linarith
end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.sample_interpolation
#print axioms SelfNormalized.FixedEndpoint.fd_polynomial
