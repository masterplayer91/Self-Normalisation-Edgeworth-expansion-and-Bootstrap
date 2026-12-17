import Corollary26LogFree

/-! For j<n the mixed sample is an average of a Gaussian rectangle probability.
The variance loss is handled by the factor √(n-j). No unproved exchange of a
derivative and an integral is made in this step. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments RowCoefficient MeasureTheory ProbabilityTheory Real Filter
open scoped BigOperators

def shifts {n p : ℕ} (j : ℕ) (x : Rows n p) : Params p :=
  Sum.elim (fun l => (∑ i : Fin n, if i.val < j then x i l else 0) / √((n-j:ℕ):ℝ))
    (fun l => (∑ i : Fin n, if i.val < j then (x i l)^2 else 0) / ((n-j:ℕ):ℝ))

def gaussianPrefix {p : ℕ} (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (n j : ℕ) : ℝ :=
  ∫ x : Rows n p, gaussianBoundary A B (shifts j x)
    ∂(Measure.pi fun _ : Fin n => (clippedLaw P (√(n:ℝ)) : Measure (Vec p)))

private theorem factor_square (u v z t : ℝ) (ht : 0 < t) :
    (u + √t*z) / √(v+t) = (z+u/√t)/√(1+v/t) := by
  have e : v+t = t*(1+v/t) := by field_simp; ring
  have ht' := (sqrt_pos_of_pos ht).ne'
  rw [e, sqrt_mul ht.le, ← div_div, add_div, mul_div_cancel_left₀ _ ht',
      add_comm (u / √t)]

theorem prefix_identity {p n j : ℕ} (hj : j < n) (P : RowLaw p)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Set (Vec p)) :
    actual P A B n j = gaussianPrefix P A B n j := by
  have tp : 0 < ((n-j:ℕ):ℝ) := by exact_mod_cast (show 0 < n-j by omega)
  have e (x : Rows n p) (z : Vec p) : hybrid A j x z =
      fun l => ((∑ k, A l k * z k) + shifts j x (.inl l)) /
        √(1 + shifts j x (.inr l)) := by
    funext l
    exact factor_square _ _ _ _ tp
  simp only [actual, stage, gaussianPrefix, gaussianBoundary, Measure.real, e]

theorem fd_congr {a g : ℕ → ℝ} {r i : ℕ}
    (eq : ∀ j, i ≤ j → j ≤ i+r → a j = g j) : fd a r i = fd g r i := by
  induction r generalizing i with
  | zero => exact eq i le_rfl le_rfl
  | succ r ih =>
    rw [fd, fd, ih (i:=i+1) (fun j h l => eq j (by omega) (by omega)),
      ih (i:=i) (fun j h l => eq j h (by omega))]

/-- Initial row differences need only the Gaussian boundary at explicit random
shifts. No Cramér bound is needed for this part of the argument. -/
def GaussianEstimate (p s : ℕ) (q M κ K : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in Filter.atTop, 2*s ≤ n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      standardRows P → momentBound P q M → spectralBounds P κ K →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      ∀ B, isRectangle B → ∀ r : ℕ, 0 < r → r < s →
      |fd (gaussianPrefix P A B n) r 0 - fd (jetPath P A B s n) r 0| ≤ C * rowBudget s n r q

theorem initial_of_gaussian {p s : ℕ} {q M κ K b ρ : ℝ}
    (h : GaussianEstimate p s q M κ K) : InitialEstimate p s q M κ K b ρ := by
  obtain ⟨C,c0,hC⟩ := h
  refine ⟨C,c0,?_⟩
  filter_upwards [hC] with n hn
  intro n2 P A std mom sp fac _ B rect r hr hs
  have eq : fd (actual P A B n) r 0 = fd (gaussianPrefix P A B n) r 0 :=
    fd_congr fun j _ hj => prefix_identity (by omega) P A B
  rw [eq]
  exact hn n2 P A std mom sp fac B rect r hr hs

end SelfNormalized.FixedEndpoint
#print axioms SelfNormalized.FixedEndpoint.initial_of_gaussian
