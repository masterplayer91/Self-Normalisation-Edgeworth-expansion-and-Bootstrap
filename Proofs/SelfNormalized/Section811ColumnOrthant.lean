/-
  §8.11, from column exceedances to the lifted orthant.
  For a parent `x`, columns `e : Fin k → Fin p`, scale `s_j = √(D_j/n)` (`D_j = Σᵢ d_ij²`) and
  threshold `t ≥ 0`, with `A_l = d_{·e(l)}/√D`, `R_l = -t d_{·e(l)}²/(2D)`:
  * `liftVec_ge_iff`: `t ≤ (liftVec A R w)_l ↔ t(1 + δ/2) ≤ L`;
  * `column_orthant_lift`: `|P(∀l, t < column_{e(l)}) - P(Y ∈ [t,∞)ᵏ)| ≤ P(strip)`, the strip being
    `∃ j ∈ e(Fin k), |L_j - t(1+δ_j/2)| ≤ tδ_j²/2`, which `strip_bound` controls under (M1).
-/
import SelfNormalized.Section811Unsmoothed

open MeasureTheory Real Finset ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- The natural scale `s_j = √(D_j/n)`. -/
def natScale (x : Rows n p) : Fin p → ℝ := fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)

/-- Linear coefficients of the lifted columns. -/
def liftA {k : ℕ} (x : Rows n p) (e : Fin k → Fin p) : Fin k → Vec n :=
  fun l i => dev x i (e l) / Real.sqrt (∑ i, dev x i (e l) ^ 2)

/-- Quadratic coefficients of the lifted columns at threshold `t`. -/
def liftR {k : ℕ} (x : Rows n p) (e : Fin k → Fin p) (t : ℝ) : Fin k → Vec n :=
  fun l i => -t * dev x i (e l) ^ 2 / (2 * ∑ i, dev x i (e l) ^ 2)

theorem liftVec_sub_eq {k : ℕ} (x : Rows n p) (e : Fin k → Fin p) (hn : 0 < n)
    (hD : ∀ j, 0 < ∑ i, dev x i j ^ 2) (t : ℝ) (w : Vec n) (l : Fin k) :
    liftVec (liftA x e) (liftR x e t) w l - t =
      linStat x (natScale x) w (e l) - t * (1 + quadDev x (natScale x) w (e l) / 2) := by
  rw [show natScale x = fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n) from rfl,
    lift_statistic_eq x w (e l) hn (hD (e l)) t]
  simp only [liftVec, liftSum, liftA, liftR]

open SelfNormalized.GaussianOrthant in
theorem column_orthant_lift (ν : ProbabilityMeasure ℝ) {k : ℕ} (x : Rows n p)
    (e : Fin k → Fin p) (hn : 0 < n) (hD : ∀ j, 0 < ∑ i, dev x i j ^ 2) {t : ℝ} (ht : 0 ≤ t) :
    |(sample ν n).real {w | ∀ l, t < column (resample x w) (e l)} -
        (sample ν n).real (liftVec (liftA x e) (liftR x e t) ⁻¹' orthant (fun _ => t))| ≤
      (sample ν n).real {w | ∃ j ∈ Finset.univ.image e,
        |linStat x (natScale x) w j - t * (1 + quadDev x (natScale x) w j / 2)| ≤
          t * quadDev x (natScale x) w j ^ 2 / 2} := by
  set μ := sample ν n
  set s := natScale x
  have hs : ∀ j, 0 < s j := fun j => Real.sqrt_pos.mpr (div_pos (hD j) (Nat.cast_pos.mpr hn))
  set J := Finset.univ.image e
  set Col := {w : Vec n | ∀ l, t < column (resample x w) (e l)}
  set Lc := liftVec (liftA x e) (liftR x e t) ⁻¹' orthant (fun _ : Fin k => t)
  set Ls := {w : Vec n | ∀ j ∈ J, t * (1 + quadDev x s w j / 2) < linStat x s w j}
  set St := {w : Vec n | ∃ j ∈ J, |linStat x s w j - t * (1 + quadDev x s w j / 2)| ≤
    t * quadDev x s w j ^ 2 / 2}
  have colJ : ∀ w, w ∈ Col ↔ ∀ j ∈ J, t < column (resample x w) j := fun w => by
    simp only [Col, J, Set.mem_setOf_eq, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
  have lcJ : ∀ w, w ∈ Lc ↔ ∀ j ∈ J, t * (1 + quadDev x s w j / 2) ≤ linStat x s w j := fun w => by
    simp only [Lc, J, Set.mem_preimage, orthant, Set.mem_setOf_eq, Finset.mem_image,
      Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun l => ?_
    have := liftVec_sub_eq x e hn hD t w l
    constructor <;> intro h <;> linarith
  have sw := fun w => exceed_lift_sandwich x s J ht hn hs w
  have h1 : Ls ⊆ Col := fun w hw => (colJ w).mpr ((sw w).1 hw)
  have h2 : Col ⊆ Ls ∪ St := fun w hw => by
    by_cases h : w ∈ Ls
    · exact Or.inl h
    · exact Or.inr ((sw w).2.2 ((colJ w).mp hw) h)
  have h3 : Ls ⊆ Lc := fun w hw => (lcJ w).mpr fun j hj => (hw j hj).le
  have h4 : Lc ⊆ Ls ∪ St := fun w hw => by
    by_cases h : w ∈ Ls
    · exact Or.inl h
    · right
      simp only [Ls, Set.mem_setOf_eq, not_forall, not_lt] at h
      obtain ⟨j, hj, hle⟩ := h
      have := (lcJ w).mp hw j hj
      refine ⟨j, hj, ?_⟩
      have heq : linStat x s w j - t * (1 + quadDev x s w j / 2) = 0 := by linarith
      rw [heq, abs_zero]; positivity
  have m1 := measureReal_mono h1 (μ := μ) (measure_ne_top _ _)
  have m2 := (measureReal_mono h2 (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  have m3 := measureReal_mono h3 (μ := μ) (measure_ne_top _ _)
  have m4 := (measureReal_mono h4 (μ := μ) (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

end Section811
end OrdinaryWildThreeHalves
