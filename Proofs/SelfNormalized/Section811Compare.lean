/-
  §8.11, Lemma 8.11.2 assembled: the fitted CDF against the Gaussian integral of the signed
  polynomial (W6).

  * `intersection_chain`: on one retained intersection `O`, noise removal (relative `δ G(O)`,
    `fitted_relative_desmoothing`) and the smoothed transform comparison (relative `ε C G(O)`,
    `relative_orthant_of_transforms`) chain to `|P(X ∈ O) - ∫_O g| ≤ (δ + ε C) G(O)`, where `g`
    is the signed (W6) density.
  * `signed_projection_assembly`: with signed reference atoms `S` (the Gaussian integral of (W6))
    and positive reference intersections `Gpos`, Debraj's `projection_to_rectangle` (Section 2)
    turns these relative errors into the CDF error
    `ρ · Σ_{|J| ≤ k+1} Gpos J + signed tail of order ≥ k+1`.
-/
import SelfNormalized.Section811Contour

open Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open SelfNormalized.RectangleSieve

/-- **Per-intersection chain.** `pX` = probability of the fitted orthant, `pXZ` = the smoothed
probability, `If` = `∫_O f` its density integral, `Ig` = `∫_O g` the (W6) Gaussian integral. -/
theorem intersection_chain {pX pXZ If Ig GO δ ε C : ℝ}
    (desmooth : |pX - pXZ| ≤ δ * GO) (density : pXZ = If)
    (smoothed : |If - Ig| ≤ ε * C * GO) :
    |pX - Ig| ≤ (δ + ε * C) * GO := by
  rw [density] at desmooth
  calc |pX - Ig| ≤ |pX - If| + |If - Ig| := abs_sub_le _ _ _
    _ ≤ δ * GO + ε * C * GO := add_le_add desmooth smoothed
    _ = _ := by ring

/-- **Lemma 8.11.2 at the CDF level.** -/
theorem signed_projection_assembly {p k : ℕ} (hkp : k + 1 ≤ p) (P S : Weights p)
    (Gpos : Finset (Fin p) → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (hP : ∀ B, 0 ≤ P B)
    (hG : ∀ J, 0 ≤ Gpos J)
    (rel : ∀ J : Finset (Fin p), J.card ≤ k + 1 →
      |intersection P J - intersection S J| ≤ ρ * Gpos J) :
    |P ∅ - S ∅| ≤ ρ * (∑ J : Finset (Fin p), Gpos J) +
      ∑ i ∈ Ico (k + 1) (p + 1), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        |intersection S J| := by
  classical
  apply (projection_to_rectangle hkp P S hP).trans
  apply add_le_add_right
  calc ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i,
        |intersection P J - intersection S J|
      ≤ ∑ i ∈ range (k + 2), ∑ J ∈ (univ : Finset (Fin p)).powersetCard i, ρ * Gpos J := by
        apply sum_le_sum; intro i hi; apply sum_le_sum; intro J hJ
        have hc : J.card = i := (mem_powersetCard.mp hJ).2
        have := mem_range.mp hi
        exact rel J (by omega)
    _ = ∑ J ∈ (range (k + 2)).biUnion (fun i => (univ : Finset (Fin p)).powersetCard i),
          ρ * Gpos J := by
        rw [sum_biUnion]
        intro i _ j _ hij
        exact disjoint_left.mpr fun J h1 h2 =>
          hij ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
    _ ≤ ∑ J : Finset (Fin p), ρ * Gpos J :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun J _ _ => mul_nonneg hρ (hG J))
    _ = _ := by rw [mul_sum]

end Section811
end OrdinaryWildThreeHalves
