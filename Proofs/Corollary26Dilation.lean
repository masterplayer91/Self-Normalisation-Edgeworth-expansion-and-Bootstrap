import Corollary26Two
import RevisedSection2Corollaries

/-! The old logarithmic theorem now discharges coefficient identification.
The only remaining analytic inputs in the higher-order branch concern
the short differences of order at least two and the mixed block. -/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments FixedEndpoint FixedEndpoint.Dilation Filter
open scoped BigOperators Matrix

theorem corollary_2_6_log_free_of_short_and_retained (s p : ℕ) (ss : 2 ≤ s) (hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1)
    (short : 3 ≤ s → ShortEstimate p s δ M κ K)
    (retained : 3 ≤ s → ∀ᶠ L : ℝ in atTop, RetainedEstimate Shield.denom L p s (s+1+δ) M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  by_cases hs : 3 ≤ s
  · have q3 : 3 ≤ (s:ℝ)+1+δ := by
      have : (3:ℝ) ≤ s := by exact_mod_cast hs
      linarith
    have safe := safe_of_retained (by positivity : 0 < (s:ℝ)+1+δ) Shield.measurable (retained hs)
    exact sharpen ss dp d1 m0 kp Kp (corollary_2_6 s p ss hp dp d1 m0 kp Kp bp r0 r1)
      (short hs) (mixed_of_safe q3 m0 Shield.measurable Shield.exact_sqrt safe)
  have eq : s = 2 := by omega
  subst s
  norm_num
  exact corollary_2_6_log_free_two p hp dp d1 m0 kp Kp bp r0 r1

end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.corollary_2_6_log_free_of_short_and_retained
