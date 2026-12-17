import EndpointStage
/-! The interpolation polynomial uses exactly the manuscript's edgeJet.
Each k-fold cumulant product receives (j/n)^k when j of the n rows have
the original law. The power is k, not the physical degree of the word. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments Real Finset
open scoped BigOperators

def piece {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p))
    (s d k : ℕ) : ℝ :=
  ((termScale ((k.factorial:ℝ)⁻¹) (jetPow (cumulantCorrection P s) k d)).map
    (fun t => t.1 * evalWord (gaussianBoundary A B) t.2 0)).sum

private theorem sum_flat {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℝ) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

theorem split_signedCoefficient {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s d : ℕ) :
    signedCoefficient P A B s d = ∑ k ∈ range (d+1), piece P A B s d k := by
  unfold signedCoefficient edgeJet
  rw [sum_flat, ← List.sum_toFinset _ List.nodup_range]
  rw [show (List.range (d+1)).toFinset = range (d+1) by ext x; simp]
  rfl

def jetPath {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n j : ℕ) : ℝ :=
  gaussianBoundary A B 0 +
    ∑ d ∈ range (s-1), ∑ k ∈ range (d+1+1),
      (j:ℝ)^k * (((√(n:ℝ))⁻¹)^(d+1) * piece P A B s (d+1) k / (n:ℝ)^k)

theorem jetPath_last {p n : ℕ} (hn : 0 < n) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s : ℕ) :
    jetPath P A B s n n = expansion P A B s n := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  unfold jetPath expansion
  congr 1
  apply sum_congr rfl; intro d _
  rw [split_signedCoefficient, mul_sum]
  apply sum_congr rfl; intro k _
  exact mul_div_cancel₀ _ (pow_pos np k).ne'

theorem jetPath_zero {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (s n : ℕ) :
    jetPath P A B s n 0 = gaussianBoundary A B 0 := by
  unfold jetPath
  suffices (∑ d ∈ range (s-1), ∑ k ∈ range (d+1+1),
      ((0:ℕ):ℝ)^k * (((√(n:ℝ))⁻¹)^(d+1) * piece P A B s (d+1) k / (n:ℝ)^k)) = 0 by
    rw [this, add_zero]
  apply sum_eq_zero; intro d _
  apply sum_eq_zero; intro k _
  cases k with
  | zero => simp [piece, jetPow, termScale]
  | succ k => simp

private theorem fd_add (a b : ℕ → ℝ) (r i : ℕ) :
    fd (fun j => a j + b j) r i = fd a r i + fd b r i := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih => simp only [fd, ih]; ring

/-- There are at most s−1 factors in any contributing cumulant product. -/
theorem jetPath_degree {p s : ℕ} (ss : 1 ≤ s) (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (n i : ℕ) :
    fd (jetPath P A B s n) s i = 0 := by
  let c : ℕ → ℕ → ℝ := fun d k =>
    ((√(n:ℝ))⁻¹)^(d+1) * piece P A B s (d+1) k / (n:ℝ)^k
  let t : ℕ → ℕ → ℝ := fun d j => ∑ k ∈ range (d+1+1), (j:ℝ)^k * c d k
  change fd (fun j => gaussianBoundary A B 0 + ∑ d ∈ range (s-1), t d j) s i = 0
  have h0 : fd (fun _ => gaussianBoundary A B 0) s i = 0 := by
    simpa using fd_monomial s 0 (by omega) (gaussianBoundary A B 0) i
  rw [fd_add, h0, zero_add, fd_sum t]
  apply sum_eq_zero; intro d hd
  change fd (fun j => ∑ k ∈ range (d+1+1), (j:ℝ)^k * c d k) s i = _
  rw [fd_sum (fun k j => (j:ℝ)^k * c d k)]
  apply sum_eq_zero; intro k hk
  exact fd_monomial _ k (by have := mem_range.mp hd; have := mem_range.mp hk; omega) _ _

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.jetPath_last
#print axioms SelfNormalized.FixedEndpoint.jetPath_degree
