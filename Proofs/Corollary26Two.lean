import FixedPopulation
import DilationEndpoint
/-! Direct endpoint statement for order two in the notation of Corollary 2.6. -/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments FixedEndpoint FixedDimension Real
open scoped BigOperators Matrix

theorem corollary_2_6_log_free_two (p : ℕ) (hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (kp : 0 < κ) (Kp : 0 < K) (bp : 0 < b) (r0 : 0 ≤ ρ) (r1 : ρ < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (3+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B 2 n| ≤ C / (n:ℝ)^((1+δ)/2) := by
  have q3 : 3 ≤ 3+δ := by linarith
  have q4 : 3+δ ≤ 4 := by linarith
  obtain ⟨C,cp,h⟩ := FixedRectangle.fixed_of_central p hp q3 q4 m0 kp Kp
    (rank:=1) (b:=b) (ρ:=ρ) zero_lt_one
    (fun _ hk _ => central_population hk q3 q4 m0 kp Kp bp r0 r1)
  refine ⟨C,cp,?_⟩
  intro n hn P A std mom sp fac gap B rect
  have g : projectedGap P ⌈1*(1+log n)⌉₊ b ρ :=
    fun J ne _ => gap J ne (by simpa using Finset.card_le_univ J)
  rw [show (1+δ)/2=(3+δ-2)/2 by ring]
  exact h n hn P A std mom sp fac g B rect

end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.corollary_2_6_log_free_two
