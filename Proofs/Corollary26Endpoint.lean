import EndpointAssembly28
import MixSmoothRemove
import MixBoundFinal

/-!
# Corollary 2.6 with the endpoint moment, fixed dimension

The result holds uniformly in the law, its covariance factor, the rectangle
and the positive sample size. The constant can depend on s, p, δ, M, κ, K,
b and ρ. The projected gap concerns the augmented row and all coordinate
subsets. The proof uses the previous logarithmic estimate for uniqueness
of the coefficients.
-/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments Filter
open scoped BigOperators Matrix

theorem retained_endpoint (s p : ℕ) (ss : 3 ≤ s) (hp : 0 < p)
    {q M κ K b ρ : ℝ} (q3 : 3 ≤ q) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∀ᶠ L : ℝ in atTop, RetainedEstimate Shield.denom L p s q M κ K b ρ := by
  have noise : Desmooth28 p s q M b ρ :=
    remove_noise p s hp (by linarith : 0 < q) M bp r0 r1
  exact retained28 s p ss hp q3 m0 kp Kp bp r0 r1 (conditional_density_reg p s) noise

end SelfNormalized.FixedEndpoint.Mixed

namespace SelfNormalized.Manuscript
open Specification Experiments FixedEndpoint
open scoped BigOperators Matrix

/-- The log-free fixed-dimensional rate at exactly q = s + 1 + δ. -/
theorem corollary_2_6_log_free (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have q3 : 3 ≤ (s:ℝ)+1+δ := by
    have sr : 2 ≤ (s:ℝ) := by exact_mod_cast ss
    linarith
  exact corollary_2_6_log_free_of_pointwise_and_retained s p ss hp dp d1 m0 kp Kp bp r0 r1
    (fun _ => Short.pointwise p s (by omega) kp Kp)
    (fun hs => Mixed.retained_endpoint s p hs hp q3 m0 kp Kp bp r0 r1)

/-- The same assertion with the supremum over all hyper-rectangles. -/
theorem corollary_2_6_log_free_sup (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    sSup {d : ℝ | ∃ B : Set (Vec p), isRectangle B ∧
      d = |rectangleMass P n B - expansion P A B s n|} ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  obtain ⟨C,cp,h⟩ := corollary_2_6_log_free s p ss hp dp d1 m0 kp Kp bp r0 r1
  refine ⟨C,cp,?_⟩
  intro n hn P A std mom sp fac gap
  apply csSup_le
  · exact ⟨_,Set.univ,⟨fun _ => Set.univ,fun _ => inferInstance,by ext x; simp⟩,rfl⟩
  rintro d ⟨B,rect,rfl⟩
  exact h n hn P A std mom sp fac gap B rect

/-- At δ = 1 the remainder is of order n^(-s/2) under s+2 moments. -/
theorem corollary_2_6_log_free_integer (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {M κ K b ρ : ℝ} (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+2) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^((s:ℝ)/2) := by
  have h := corollary_2_6_log_free s p ss hp zero_lt_one le_rfl m0 kp Kp bp r0 r1
  rw [show (s:ℝ)+1+1=s+2 by ring,sub_add_cancel] at h
  exact h

end SelfNormalized.Manuscript
open SelfNormalized.Manuscript SelfNormalized.FixedEndpoint
#check corollary_2_6_log_free
#check corollary_2_6_log_free_sup
#check corollary_2_6_log_free_integer
#print axioms Short.pointwise
#print axioms Mixed.retained_endpoint
#print axioms corollary_2_6_log_free
#print axioms corollary_2_6_log_free_sup
#print axioms corollary_2_6_log_free_integer
