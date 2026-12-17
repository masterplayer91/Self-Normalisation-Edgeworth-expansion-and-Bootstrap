import EndpointComparison
/-! Extend a uniform large-n bound to all n without assuming any additional
coefficient bounds. Sample at s larger sizes with equally spaced values of
1 / √n, then extrapolate the exact degree-(s-1) polynomial. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open MeasureTheory Specification Experiments Real Finset
open scoped BigOperators

private theorem fd_short {s : ℕ} (f : ℕ → ℝ) {E : ℝ} (short : ∀ j, j < s → |f j| ≤ E)
    (r j : ℕ) (h : j+r < s) : |fd f r j| ≤ 2^r * E := by
  induction r generalizing j with
  | zero => simpa [fd] using short j (by omega)
  | succ r ih =>
    rw [fd]
    apply (abs_sub ..).trans
    exact (add_le_add (ih (j+1) (by omega)) (ih j (by omega))).trans_eq
      (by rw [pow_succ]; ring)

theorem extrapolate {s : ℕ} (f : ℕ → ℝ) {E : ℝ} (ep : 0 ≤ E)
    (short : ∀ j, j < s → |f j| ≤ E) (degree : ∀ i, fd f s i = 0) (m : ℕ) :
    |f m| ≤ ((s:ℝ)+1) * ((1+(m:ℝ)*2)^s * E) := by
  apply descend (by positivity)
  · intro r hr
    have h := fd_short f short r 0 (by omega)
    calc
      _ ≤ (m:ℝ)^r * (2^r*E) := mul_le_mul_of_nonneg_left h (by positivity)
      _ = ((m:ℝ)*2)^r * E := by rw [mul_pow, mul_assoc]
      _ ≤ (1+(m:ℝ)*2)^r * E := by gcongr; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by simp) hr.le) ep
  · intro i _
    rw [degree, abs_zero, mul_zero]; positivity

def dilated {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n L j : ℕ) : ℝ :=
  gaussianBoundary A B 0 + ∑ d ∈ range (s-1),
    ((j+1:ℕ):ℝ)^(d+1) * ((stepSize n / (L:ℝ))^(d+1) * signedCoefficient P A B s (d+1))

theorem dilated_eq {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n L j t : ℕ) (te : L=(j+1)*t) :
    dilated P A B s n L j = expansion P A B s (n*t^2) := by
  unfold dilated expansion
  congr 1
  apply sum_congr rfl; intro d _
  rw [← mul_assoc, ← mul_pow]
  have x : ((j+1:ℕ):ℝ) * (stepSize n / (L:ℝ)) = (√((n*t^2:ℕ):ℝ))⁻¹ := by
    rw [te, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, sqrt_mul (Nat.cast_nonneg _),
      sqrt_sq (Nat.cast_nonneg _), stepSize, ← mul_div_assoc]
    rw [mul_div_mul_left _ _ (by positivity : ((j+1:ℕ):ℝ) ≠ 0), div_eq_mul_inv, mul_inv]
  rw [x]

private theorem fd_shift (a : ℕ → ℝ) (r i : ℕ) :
    fd (fun j => a (j+1)) r i = fd a r (i+1) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => rw [fd, ih, ih]; rfl

private theorem fd_add' (a b : ℕ → ℝ) (r i : ℕ) :
    fd (fun j => a j + b j) r i = fd a r i + fd b r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [fd, ih]; ring

theorem dilated_degree {p s : ℕ} (ss : 1 ≤ s) (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) (n L i : ℕ) :
    fd (dilated P A B s n L) s i = 0 := by
  let c := fun d : ℕ => (stepSize n / (L:ℝ))^(d+1) * signedCoefficient P A B s (d+1)
  let f := fun (d j : ℕ) => (j:ℝ)^(d+1) * c d
  have h0 : fd (fun _ => gaussianBoundary A B 0) s i = 0 := by
    simpa using fd_monomial s 0 (by omega) (gaussianBoundary A B 0) i
  change fd (fun j => gaussianBoundary A B 0 + ∑ d ∈ range (s-1), f d (j+1)) s i = 0
  rw [fd_add', h0, zero_add, fd_shift (fun j => ∑ d ∈ range (s-1), f d j), fd_sum f]
  apply sum_eq_zero; intro d hd
  exact fd_monomial _ (d+1) (by have := mem_range.mp hd; omega) (c d) _

theorem mass_bound {p : ℕ} (P : RowLaw p) (n : ℕ) (B : Set (Vec p)) :
    |rectangleMass P n B| ≤ 1 := by
  letI : IsProbabilityMeasure (P : Measure (Vec p)) := P.2
  letI : IsProbabilityMeasure (Measure.pi (fun _ : Fin n => (P : Measure (Vec p)))) :=
    Measure.pi.instIsProbabilityMeasure _
  rw [abs_of_nonneg (show 0 ≤ rectangleMass P n B from ENNReal.toReal_nonneg)]
  exact measureReal_le_one

def spread (s N : ℕ) := (N+1)*s.factorial
def coarseConstant (s N : ℕ) (C : ℝ) : ℝ :=
  1 + ((s:ℝ)+1) * ((1+((spread s N - 1:ℕ):ℝ)*2)^s * (1+C))

/-- Large-n control is required only at the same P, A and B. The constant
depends on s, the uniform threshold and C, never on the row law. -/
theorem coarse_all {p s N : ℕ} (ss : 1 ≤ s) {a C : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ C)
    (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (h : ∀ k : ℕ, N ≤ k → 0 < k →
      |rectangleMass P k B - expansion P A B s k| ≤ C / (k:ℝ)^a)
    (n : ℕ) (hn : 0 < n) :
    |rectangleMass P n B - expansion P A B s n| ≤ coarseConstant s N C := by
  let L := spread s N
  let f := dilated P A B s n L
  have lp : 0 < L := Nat.mul_pos (Nat.succ_pos _) (Nat.factorial_pos s)
  have short (j : ℕ) (hj : j < s) : |f j| ≤ 1+C := by
    obtain ⟨t, ht⟩ := Nat.dvd_factorial (Nat.succ_pos j) (show j+1 ≤ s by omega)
    have tp : 0 < t := by
      have e := Nat.factorial_pos s
      rw [ht] at e
      exact Nat.pos_of_mul_pos_left e
    let u := (N+1)*t
    have hu : N+1 ≤ u := Nat.le_mul_of_pos_right _ tp
    have eq : L = (j+1)*u := by unfold L spread u; rw [ht, Nat.succ_eq_add_one j]; ring
    let k := n*u^2
    have uk : u ≤ k := by
      apply le_trans _ (Nat.le_mul_of_pos_left (u^2) hn)
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
    have k1 : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
    have eq' : f j = expansion P A B s k := dilated_eq P A B s n L j u eq
    rw [eq']
    have h' := (h k (by omega) (by omega)).trans (div_le_self hc (one_le_rpow k1 ha))
    have triangle := abs_sub_le (expansion P A B s k) (rectangleMass P k B) 0
    rw [sub_zero, sub_zero, abs_sub_comm] at triangle
    exact triangle.trans (by linarith [mass_bound P k B])
  have final : f (L-1) = expansion P A B s n := by
    simpa using dilated_eq P A B s n L (L-1) 1 (by omega)
  have ext := extrapolate f (by linarith : 0 ≤ 1+C) short
    (dilated_degree ss P A B n L) (L-1)
  rw [final] at ext
  exact (abs_sub ..).trans (add_le_add (mass_bound P n B) ext)

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.coarse_all
