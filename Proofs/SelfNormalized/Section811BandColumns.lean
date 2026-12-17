/-
  §8.11, the band parameters from the column data.
  For row vectors `A_j, R_j ∈ ℝⁿ` (`j < k`), with per-coordinate norms `Σⱼ Aⱼᵢ² ≤ ρ_A²`,
  `Σⱼ Rⱼᵢ² ≤ ρ_R²`, a Gram lower bound `g_A|x|² ≤ Σᵢ(Σⱼ xⱼAⱼᵢ)²`, a covariance lower bound
  `λ|x|² ≤ qf(x)`, and a tilt radius `|a|² ≤ s²`:
  * `norm_zsum_le`: `‖Σⱼ(aⱼ - 2πiξⱼ)Mⱼ‖ ≤ |Σⱼ aⱼMⱼ| + 2π‖ξ‖ρ`;
  * `bandHyp_of_columns`: `BandHyp` holds with
    `r₂ ≤ min(v₀/(2πρ_R), u₁/(2πρ_A))`, `g = 4π²g_A`, `β₀ = sρ_A B + sρ_R(B²+1)`,
    `β₁ = 2π(ρ_A B + ρ_R(B²+1))`, `b = β₀ + β₁ r`, as soon as the explicit `bandError ≤ ε`.
-/
import SelfNormalized.Section811PerIntersection

open MeasureTheory Real Finset Complex ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem abs_sum_mul_le_vec {k : ℕ} (x M : Fin k → ℝ) {s ρ : ℝ} (hs : 0 ≤ s) (hρ : 0 ≤ ρ)
    (hx : ∑ j, x j ^ 2 ≤ s ^ 2) (hM : ∑ j, M j ^ 2 ≤ ρ ^ 2) : |∑ j, x j * M j| ≤ s * ρ := by
  rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow]
  calc (∑ j, x j * M j) ^ 2 ≤ (∑ j, x j ^ 2) * ∑ j, M j ^ 2 := by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x M
    _ ≤ s ^ 2 * ρ ^ 2 := mul_le_mul hx hM (Finset.sum_nonneg fun j _ => sq_nonneg _) (sq_nonneg _)

theorem norm_zsum_le {k : ℕ} (a : Fin k → ℝ) (ξ : EuclideanSpace ℝ (Fin k)) (M : Fin k → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hM : ∑ j, M j ^ 2 ≤ ρ ^ 2) :
    ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * M j‖ ≤ |∑ j, a j * M j| + 2 * π * (‖ξ‖ * ρ) := by
  have e : ∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * M j =
      ((∑ j, a j * M j : ℝ) : ℂ) - ((2 * π * ∑ j, ξ j * M j : ℝ) : ℂ) * I := by
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact mul_le_mul_of_nonneg_left (abs_sum_mul_le ξ M hρ hM) (by positivity)

variable {ν : ProbabilityMeasure ℝ} {B : ℝ}

theorem bandHyp_of_columns (hB : 0 ≤ B) {T c v₀ u₁ : ℝ} {k n : ℕ} (A R : Fin k → Vec n)
    (v : ℝ≥0) (ε : ℝ) (a : Fin k → ℝ) {s ρA ρR gA lam r r₂ : ℝ} (hs : 0 ≤ s) (hρA : 0 ≤ ρA)
    (hρR : 0 ≤ ρR) (ha : ∑ j, a j ^ 2 ≤ s ^ 2)
    (hA : ∀ i, ∑ j, A j i ^ 2 ≤ ρA ^ 2) (hR : ∀ i, ∑ j, R j i ^ 2 ≤ ρR ^ 2)
    (hT : s * ρA ≤ T) (hsB : s * ρA * B ≤ 1)
    (hgA : ∀ x : Fin k → ℝ, gA * ∑ j, x j ^ 2 ≤ ∑ i, (∑ j, x j * A j i) ^ 2)
    (hcg : 0 < c * (4 * π ^ 2 * gA)) (hlam : 0 < lam)
    (hqf : ∀ x, lam * ∑ j, x j ^ 2 ≤ qf (liftCov ν A R) x)
    (hr : 0 ≤ r) (hr₂ : 0 ≤ r₂) (hδ : 2 * π * (r₂ * ρR) ≤ v₀) (hβ : 2 * π * (r₂ * ρA) ≤ u₁)
    (hb : (s * ρA * B + s * ρR * (B ^ 2 + 1)) + 2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r ≤ 1 / 4)
    (hsmall : (n * ((s * ρA * B + s * ρR * (B ^ 2 + 1)) +
        2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r) ^ 3) / 6 +
      n * ((s * ρA * B + s * ρR * (B ^ 2 + 1)) + 2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r) ^ 4 ≤ 1)
    (herr : bandError ν B c u₁ A R a v r r₂ (4 * π ^ 2 * gA) lam
      (s * ρA * B + s * ρR * (B ^ 2 + 1)) (2 * π * (ρA * B + ρR * (B ^ 2 + 1)))
      (fun _ => (s * ρA * B + s * ρR * (B ^ 2 + 1)) + 2 * π * (ρA * B + ρR * (B ^ 2 + 1)) * r)
      ≤ ε) :
    BandHyp ν B T c v₀ u₁ A R v ε a := by
  set β₀ := s * ρA * B + s * ρR * (B ^ 2 + 1)
  set β₁ := 2 * π * (ρA * B + ρR * (B ^ 2 + 1))
  have hα : ∀ i, |∑ j, a j * A j i| ≤ s * ρA := fun i => abs_sum_mul_le_vec a _ hs hρA ha (hA i)
  have hγ : ∀ i, |∑ j, a j * R j i| ≤ s * ρR := fun i => abs_sum_mul_le_vec a _ hs hρR ha (hR i)
  have hlin : ∀ ξ : EuclideanSpace ℝ (Fin k), ∀ i,
      ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * A j i‖ * B +
        ‖∑ j, ((a j : ℂ) - 2 * π * ξ j * I) * R j i‖ * (B ^ 2 + 1) ≤ β₀ + β₁ * ‖ξ‖ := by
    intro ξ i
    have e1 := (norm_zsum_le a ξ _ hρA (hA i)).trans (add_le_add_right (hα i) _)
    have e2 := (norm_zsum_le a ξ _ hρR (hR i)).trans (add_le_add_right (hγ i) _)
    have := add_le_add (mul_le_mul_of_nonneg_right e1 hB)
      (mul_le_mul_of_nonneg_right e2 (by positivity : (0 : ℝ) ≤ B ^ 2 + 1))
    refine this.trans (le_of_eq ?_)
    simp only [β₀, β₁]; ring
  have h0 : 0 ≤ β₀ := by positivity
  have h1 : 0 ≤ β₁ := by positivity
  refine ⟨fun i => (hα i).trans hT, fun i => (mul_le_mul_of_nonneg_right (hα i) hB).trans hsB,
    r, r₂, 4 * π ^ 2 * gA, lam, β₀, β₁, fun _ => β₀ + β₁ * r, hr, hr₂, hcg, hlam, h0, h1,
    fun _ => hb, ?_, fun ξ hξ i => (hlin ξ i).trans ?_, hlin, hqf, fun ξ hξ i => ?_,
    fun ξ hξ i => ?_, fun ξ => ?_, herr⟩
  · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsmall
  · exact add_le_add_left (mul_le_mul_of_nonneg_left hξ h1) _
  · have e : ∑ j, (-(2 * π * ξ j)) * R j i = -(2 * π) * ∑ j, ξ j * R j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    refine le_trans ?_ hδ
    refine mul_le_mul_of_nonneg_left ((abs_sum_mul_le ξ _ hρR (hR i)).trans ?_) (by positivity)
    exact mul_le_mul_of_nonneg_right hξ hρR
  · have e : ∑ j, (-(2 * π * ξ j)) * A j i = -(2 * π) * ∑ j, ξ j * A j i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e]
    have hb' : |-(2 * π) * ∑ j, ξ j * A j i| ≤ u₁ := by
      rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      refine le_trans ?_ hβ
      refine mul_le_mul_of_nonneg_left ((abs_sum_mul_le ξ _ hρA (hA i)).trans ?_) (by positivity)
      exact mul_le_mul_of_nonneg_right hξ hρA
    have := sq_le_sq' (neg_le_of_abs_le hb') (le_of_abs_le hb')
    exact this
  · have hx := hgA (fun j => -(2 * π * ξ j))
    have hs' : ∑ j, (-(2 * π * ξ j)) ^ 2 = 4 * π ^ 2 * ‖ξ‖ ^ 2 := by
      rw [euclid_norm_sq, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hs'] at hx
    linarith

end Section811
end OrdinaryWildThreeHalves
