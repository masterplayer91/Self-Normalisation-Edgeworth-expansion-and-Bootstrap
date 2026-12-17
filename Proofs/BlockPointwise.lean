import BlockCenter
/-! The new short-row obligation involves only pointwise alternating sums of
Gaussian boundary probabilities, their corrections and Taylor bounds. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Block
open Specification Experiments OperatorCylinder Dilation MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

def Pointwise (p s : ℕ) (κ K : ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ N : ℕ, ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
    spectralBounds P κ K → (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
    ∀ B : Set (Vec p), MeasurableSet B →
    ∀ j : ℕ, j < s-2 → ∃ c : ℕ → Rows (j+2) p → ℝ,
    ∀ n : ℕ, N ≤ n → ∃ a : Correction p (j+1),
      (∀ i l, Measurable (a i l) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |a i l x| ≤ L * weight x ^ 2) ∧
      Local s D (stepSize n) (fun x => alternating A B n x - adjust a x) c

theorem tests_of_pointwise (ss : 2 ≤ s) (dp : 0 < δ) (h : Pointwise p s κ K) :
    Tests p s δ M κ K := by
  obtain ⟨D,dn,N,hN⟩ := h
  refine ⟨D,dn,N+s,?_⟩
  intro P A std mom sp fac B rect j hj
  have mb : MeasurableSet B := by
    obtain ⟨I,hI,rfl⟩ := rect
    simp only [Set.setOf_forall]
    exact MeasurableSet.iInter fun k => (measurable_pi_apply _) (hI k).measurableSet
  obtain ⟨c,hc⟩ := hN P A sp fac B mb j hj
  refine ⟨c,?_⟩
  intro n hn
  obtain ⟨a,ha,st⟩ := hc n (by omega)
  have sn : 2 ≤ (s:ℝ) := by exact_mod_cast ss
  refine ⟨_, adjusted_eval P std mom (by linarith) A mb (by omega) a ?_, st⟩
  intro i l
  obtain ⟨ma,L,ln,hl⟩ := ha i l
  apply (integrate_weight P mom (by positivity) (a i l) ma ln ?_).1
  intro x
  apply (hl x).trans
  apply mul_le_mul_of_nonneg_left _ ln
  rw [← rpow_two]
  exact rpow_le_rpow_of_exponent_le (weight_ge _) (by linarith)

theorem short_of_pointwise (ss : 2 ≤ s) (dp : 0 < δ) (d1 : δ ≤ 1) (m0 : 0 ≤ M)
    (h : Pointwise p s κ K) : ShortEstimate p s δ M κ K :=
  short_of_tests ss dp d1 m0 (tests_of_pointwise ss dp h)

end SelfNormalized.FixedEndpoint.Block
#print axioms SelfNormalized.FixedEndpoint.Block.short_of_pointwise
