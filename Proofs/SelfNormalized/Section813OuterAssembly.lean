/-
  §8.12–8.13, outer level data from the proven pieces. The outer reference CDF at parent `x` is
  the base Gaussian max CDF translated so that its value at `s` is the calibrated level `β(x)`:
  `G x v = G_A(v + tβ(x) - s)` with `G_A(tβ(x)) = β(x)`. The retained fitted CDF of the parent is
  `G_A(u + Hin x)` up to `E₁ x` (`inner_shifted` at `y = x`, `Hin = innerC/g`), so the outer
  shift is `Hout = Hin - (tβ - s)` (`outerLevelOf`). The outer moved field is supplied by
  `outer_moved_rowsum` with the remainder `Hout - h₀ - rowSumH φ` (`outer_moved_field`).
-/
import SelfNormalized.Section812OuterMoved

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- The outer shift. -/
def Hout (s : ℝ) (tβ Hin : Rows n p → ℝ) (x : Rows n p) : ℝ := Hin x - (tβ x - s)

/-- **Outer level data from the parent-level retained expansion.** -/
def outerLevelOf [NeZero p] (P : ProbabilityMeasure (Vec p)) (ν : ProbabilityMeasure ℝ)
    (β : Rows n p → ℝ) (a e s c f₀ : ℝ) (A : Matrix (Fin p) (Fin p) ℝ)
    (tβ Hin E₁ E₂ : Rows n p → ℝ) (bad : Set (Rows n p)) (hf : 0 < f₀)
    (hGt : ∀ x ∉ bad, gaussianMaxCDF A (tβ x) = β x)
    (hE : ∀ x ∉ bad, 0 < E₁ x + E₂ x)
    (slopeR : ∀ x ∉ bad, gaussianMaxCDF A (tβ x) + f₀ * (2 * (E₁ x + E₂ x) / f₀) ≤
      gaussianMaxCDF A (tβ x + 2 * (E₁ x + E₂ x) / f₀))
    (slopeL : ∀ x ∉ bad, gaussianMaxCDF A (tβ x - 2 * (E₁ x + E₂ x) / f₀) ≤
      gaussianMaxCDF A (tβ x) - f₀ * (2 * (E₁ x + E₂ x) / f₀))
    (retained : ∀ x ∉ bad, ∀ u ∈ ({s - Hout s tβ Hin x + 2 * (E₁ x + E₂ x) / f₀,
        s - Hout s tβ Hin x - 2 * (E₁ x + E₂ x) / f₀} : Set ℝ),
      |retainedFitCDF ν c x u - gaussianMaxCDF A (u + Hin x)| ≤ E₁ x)
    (deletion : ∀ x ∉ bad, ∀ u ∈ ({s - Hout s tβ Hin x + 2 * (E₁ x + E₂ x) / f₀,
        s - Hout s tβ Hin x - 2 * (E₁ x + E₂ x) / f₀} : Set ℝ),
      |retainedFitCDF ν c x u - fitCDF ν x u| ≤ E₂ x)
    (moved : |(sample P n).real {x | score x + Hout s tβ Hin x ≤ s} - a| ≤ e)
    (crossing : (sample P n).real bad +
      (sample P n).real {x | |score x + Hout s tβ Hin x - s| ≤ 2 * (2 * E₁ x / f₀)} +
      (sample P n).real {x | |score x + Hout s tβ Hin x - s| ≤ 2 * (2 * E₂ x / f₀)} ≤ e) :
    DoubleWild.OuterLevelData P ν β a e :=
  DoubleWild.OuterLevelData.ofExpansion P ν β a e s c f₀
    (fun x v => gaussianMaxCDF A (v + (tβ x - s))) (Hout s tβ Hin) E₁ E₂ bad hf
    (fun x hx => by simp only [add_sub_cancel]; exact hGt x hx) hE
    (fun x hx => by
      simp only [add_sub_cancel]
      rw [show s + 2 * (E₁ x + E₂ x) / f₀ + (tβ x - s) = tβ x + 2 * (E₁ x + E₂ x) / f₀ by ring]
      exact slopeR x hx)
    (fun x hx => by
      simp only [add_sub_cancel]
      rw [show s - 2 * (E₁ x + E₂ x) / f₀ + (tβ x - s) = tβ x - 2 * (E₁ x + E₂ x) / f₀ by ring]
      exact slopeL x hx)
    (fun x hx u hu => by
      show |_ - gaussianMaxCDF A (u + Hout s tβ Hin x + (tβ x - s))| ≤ _
      rw [show u + Hout s tβ Hin x + (tβ x - s) = u + Hin x by unfold Hout; ring]
      exact retained x hx u hu)
    deletion moved crossing

/-- **The outer moved field from the row-sum expansion.** -/
theorem outer_moved_field [NeZero p] (P : ProbabilityMeasure (Vec p)) (hn : 0 < n)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {s a K R L E : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm s K R) (hf : 0 < gt lam Bm s) (hGt : gaussianMaxCDF A s = a)
    (C : ℝ → ℝ) (φ : Vec p → ℝ) (tβ Hin : Rows n p → ℝ)
    (hR : |C s / gt lam Bm s| ≤ R)
    (hexp : OuterMovedExpansion P n (s - C s / gt lam Bm s) (rowSumH φ) A C E)
    (hC : |C (s - C s / gt lam Bm s) - C s| ≤ L * |C s / gt lam Bm s|) :
    |(sample P n).real {x | score x + Hout s tβ Hin x ≤ s} - a| ≤
      E + K * (C s / gt lam Bm s) ^ 2 + L * |C s / gt lam Bm s| +
        ((sample P n).real {x | s - C s / gt lam Bm s < rowSumH φ x} +
          (sample P n).real {x | ∃ j, |outerStat (s - C s / gt lam Bm s) (rowSumH φ) x j -
            (s - C s / gt lam Bm s)| ≤ outerStrip (s - C s / gt lam Bm s) (rowSumH φ) x j}) +
        (sample P n).real {x | |score x + (C s / gt lam Bm s + rowSumH φ x) - s| ≤
          |Hout s tβ Hin x - C s / gt lam Bm s - rowSumH φ x|} := by
  have h := outer_moved_rowsum P hn A Bm hl hcov hK hD hf hGt C φ
    (fun x => Hout s tβ Hin x - C s / gt lam Bm s - rowSumH φ x) hR hexp hC
  have e : {x : Rows n p | score x + Hout s tβ Hin x ≤ s} =
      {x | score x + (C s / gt lam Bm s + rowSumH φ x +
        (Hout s tβ Hin x - C s / gt lam Bm s - rowSumH φ x)) ≤ s} := by
    ext x; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [e]; exact h

end Section811
end OrdinaryWildThreeHalves
