/-
  The empty intersection: the order-`d` Edgeworth weight has total mass one, so the lift error
  of `J = ∅` vanishes (the `hempty` input of `hJ_of_data`).
-/
import SelfNormalized.Section814LiftRegime

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.GaussianOrthant

theorem lowSum_zero {n : ℕ} {R : Type*} [CommRing R] (d : ℕ) : lowSum d (fun _ : Fin n => (0 : R)) = 1 := by
  unfold lowSum
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T _ hT
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    exact Finset.prod_eq_zero hi rfl
  · intro h; exfalso; apply h; simp

/-- The order-`d` Edgeworth weight has total mass one. -/
theorem edgeρd_integral_one {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (d : ℕ) {n : ℕ} :
    ∫ x, edgeρd ν d x ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) = 1 := by
  have h := edgeworth_vector_d weights hB d (n := n) (fun _ => 0) (fun _ => 0)
  have hg : ∀ q, gRow ν 0 0 q = 1 := fun q => by simp [gRow]
  simp only [hg, Finset.prod_const_one, mul_one] at h
  have hl : ∀ w, liftRow B 0 0 w = 0 := fun w => by simp [liftRow]
  simp only [hl] at h
  norm_num at h
  rw [lowSum_zero] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

theorem orthant_empty_univ {p : ℕ} (s : ℝ) :
    orthant (fun _ : Fin (∅ : Finset (Fin p)).card => s) = Set.univ := by
  ext z
  simp only [Set.mem_univ, iff_true]
  intro i
  exact absurd i.2 (by simp)

/-- **The empty intersection has no lift error.** -/
theorem lift_empty {p : ℕ} {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (d : ℕ) {n : ℕ} (y : Rows n p) (s : ℝ) :
    |(sample ν n).real (liftVec (liftA y (enumJ ∅)) (liftR y (enumJ ∅) s) ⁻¹'
        orthant (fun _ => s)) - edgeWd ν d y s ∅| = 0 := by
  unfold edgeWd
  rw [orthant_empty_univ, Set.preimage_univ, Set.preimage_univ, Measure.restrict_univ,
    edgeρd_integral_one weights hB d, measureReal_univ_eq_one]
  simp

end Section811
end OrdinaryWildThreeHalves
