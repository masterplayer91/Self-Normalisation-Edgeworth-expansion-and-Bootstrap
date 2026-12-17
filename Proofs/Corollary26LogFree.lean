import EndpointUniform
/-! The log-free Corollary 2.6 reduction.
The two analytic inputs below are hypotheses, not axioms. No positive moment
margin and no logarithmic multiplier occur in the statement. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint
open Specification Experiments Real Filter
open scoped BigOperators Topology

/-- The uniform threshold comes before the row law and the rectangle.
The condition on n ensures that the initial comparisons see only short
prefixes of the path, never its sample endpoint. -/
def RowsEstimate (p s : ℕ) (q M κ K b ρ : ℝ)
    (U : RowLaw p → Matrix (Fin p) (Fin p) ℝ → Set (Vec p) → ℕ → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, 2*s ≤ n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      standardRows P → momentBound P q M → spectralBounds P κ K →
      (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      projectedGap P p b ρ → ∀ B, isRectangle B → U P A B n C

def InitialEstimate (p s : ℕ) (q M κ K b ρ : ℝ) : Prop :=
  RowsEstimate p s q M κ K b ρ (fun P A B n C => InitialRows P A B s n q C)

def MixedEstimate (p s : ℕ) (q M κ K b ρ : ℝ) : Prop :=
  RowsEstimate p s q M κ K b ρ (fun P A B n C => MixedRows P A B s n C)

theorem rate_from_rows {p s : ℕ} (ss : 2 ≤ s) {q M κ K b ρ : ℝ}
    (q2 : 2 < q) (hi : q ≤ (s+2:ℕ)) (m0 : 0 ≤ M)
    (hI : InitialEstimate p s q M κ K b ρ) (hM : MixedEstimate p s q M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P q M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^((q-2)/2) := by
  obtain ⟨U,un,hu⟩ := hI
  obtain ⟨V,vn,hv⟩ := hM
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((hu.and hv).and (eventually_ge_atTop (2*s)))
  let T := (p:ℝ)*M + ((s:ℝ)+1)*(2*(U+V))
  let a := (q-2)/2
  have a0 : 0 ≤ a := by unfold a; linarith
  have t0 : 0 ≤ T := by unfold T; positivity
  let W := coarseConstant s N T
  have w0 : 0 < W := by unfold W coarseConstant; positivity
  let C := 1 + T + W*((N:ℝ)+1)^a
  have ct : T ≤ C := by unfold C; linarith [show 0 < W*((N:ℝ)+1)^a by positivity]
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro n hn P A std mom sp fac gap B rect
  have large (k : ℕ) (hk : N ≤ k) (kp : 0 < k) :
      |rectangleMass P k B - expansion P A B s k| ≤ T / (k:ℝ)^a := by
    obtain ⟨⟨h₁,h₂⟩,hk'⟩ := hN k hk
    apply compare_rows ss kp (by linarith : 0 ≤ q) hi (add_nonneg un vn) P A mom rect
    · intro r hr hrs
      have h0 : 0 ≤ rowBudget s k r q := by unfold rowBudget stepSize; positivity
      exact (h₁ hk' P A std mom sp fac gap B rect r hr hrs).trans
        (mul_le_mul_of_nonneg_right (by linarith) h0)
    · intro i hi'
      have h0 : 0 ≤ (stepSize k)^(3*s) := by unfold stepSize; positivity
      exact (h₂ hk' P A std mom sp fac gap B rect i hi').trans
        (mul_le_mul_of_nonneg_right (by linarith) h0)
  by_cases hn' : N ≤ n
  · exact (large n hn' hn).trans (div_le_div_of_nonneg_right ct (by positivity))
  have bound := coarse_all (by omega : 1 ≤ s) a0 t0 P A B large n hn
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have le : (n:ℝ) ≤ (N:ℝ)+1 := by
    have : (n:ℝ) ≤ N := by exact_mod_cast (show n ≤ N by omega)
    linarith
  apply bound.trans
  change W ≤ C / (n:ℝ)^a
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (rpow_le_rpow np.le le a0) w0.le).trans
  unfold C; linarith

end SelfNormalized.FixedEndpoint

namespace SelfNormalized.Manuscript
open Specification Experiments FixedEndpoint
open scoped BigOperators Matrix

/-- Conditional version of the log-free rate. The two additional premises
are the only outstanding inputs to this reduction. -/
theorem corollary_2_6_log_free_of_rows (s p : ℕ) (ss : 2 ≤ s) (_hp : 0 < p)
    {δ M κ K b ρ : ℝ} (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (_kp : 0 < κ) (_Kp : 0 < K) (_bp : 0 < b) (_r0 : 0 ≤ ρ) (_r1 : ρ < 1)
    (initial : InitialEstimate p s (s+1+δ) M κ K b ρ)
    (mixed : MixedEstimate p s (s+1+δ) M κ K b ρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    standardRows P → momentBound P (s+1+δ) M → spectralBounds P κ K →
    (∀ i j, (∑ l, A i l * A j l) = correl P i j) → projectedGap P p b ρ →
    ∀ B, isRectangle B →
    |rectangleMass P n B - expansion P A B s n| ≤ C / (n:ℝ)^(((s:ℝ)-1+δ)/2) := by
  have sr : (2:ℝ) ≤ s := by exact_mod_cast ss
  have lo : 2 < (s:ℝ)+1+δ := by linarith
  have hi : (s:ℝ)+1+δ ≤ (s+2:ℕ) := by push_cast; linarith
  rw [show ((s:ℝ)-1+δ)/2 = ((s:ℝ)+1+δ-2)/2 by ring]
  exact rate_from_rows ss lo hi m0 initial mixed

end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.corollary_2_6_log_free_of_rows
