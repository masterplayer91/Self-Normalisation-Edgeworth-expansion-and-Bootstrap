import ShortCenterBounds
import ShortCenterCorrection
/-! Exact substitution at uncorrected corners, and existence of the
admissible correction for every smooth short Gaussian chart. -/
noncomputable section
namespace SelfNormalized.FixedEndpoint.Short
open Specification Experiments OperatorCylinder Dilation Block MeasureTheory Real Finset Filter
open scoped BigOperators Topology Matrix
variable {p s r n : ℕ} {κ K M δ q : ℝ}

open RowCoefficient
open scoped ContDiff

theorem J_selected (hn : 2*r ≤ n) (np : 0 < n) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (S : Finset (Fin r)) (x : Rows r p) :
    J (H A B) n [] S x = selected A B n S (clip n x) := by
  have np' : 0 < (n:ℝ) := by exact_mod_cast np
  have cs : S.card ≤ r := by simpa using card_le_univ S
  have denom : 1 - (∑ i, (zclip n x S i).1 ^ 2) = ((n-S.card:ℕ):ℝ)/(n:ℝ) := by
    rw [first_sq,stepSize,inv_pow,sq_sqrt np'.le,Nat.cast_sub (by omega)]
    field_simp
  have sm (f : Fin r → ℝ) : (∑ i : Fin r, if i ∈ S then f i else 0) = ∑ i : S, f i := by
    rw [← sum_subtype S (fun i => Iff.rfl) f,← sum_filter]
    simp
  change H A B (zclip n x S) = _
  unfold H Block.selected full
  apply congrArg (gaussianBoundary A B)
  funext l
  cases l with
  | inl l =>
    have e (i : Fin r) : (zclip n x S i).2 l =
        if i ∈ S then stepSize n * clip n x i l else 0 := by
      rw [zclip_apply]
      split <;> rfl
    simp only [Sum.elim_inl,denom,e]
    rw [sm (fun i => stepSize n * clip n x i l), ← mul_sum, stepSize,
      sqrt_div (Nat.cast_nonneg _),inv_mul_eq_div, div_div_div_cancel_right₀ (by positivity)]
  | inr l =>
    have e (i : Fin r) : (zclip n x S i).2 l ^ 2 =
        if i ∈ S then stepSize n ^ 2 * (clip n x i l)^2 else 0 := by
      rw [zclip_apply]
      split
      · exact mul_pow _ _ _
      · simp
    simp only [Sum.elim_inr,denom,e]
    rw [sm (fun i => stepSize n ^ 2 * (clip n x i l)^2), ← mul_sum,stepSize,
      inv_pow,sq_sqrt np'.le, inv_mul_eq_div, div_div_div_cancel_right₀ np'.ne']

theorem gaussian_correction (hn : 2*(r+1) ≤ n) (np : 0 < n) (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Set (Vec p)) (sm : ContDiffOn ℝ ∞ (H (r:=r+1) A B) U) :
    ∃ a : Correction p r,
      (∀ i l, Measurable (a i l) ∧ ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |a i l x| ≤ L * weight x ^ 2) ∧
      (fun x => alternating A B n x - adjust a x) = normalized (J (H A B) n) n :=
  correction (J_bounded hn np sm) n A B (J_selected hn np A B)

end SelfNormalized.FixedEndpoint.Short
#print axioms SelfNormalized.FixedEndpoint.Short.gaussian_correction
