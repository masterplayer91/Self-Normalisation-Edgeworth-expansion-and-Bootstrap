import HD44.WZSep
open Real MeasureTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
namespace Envelope
variable {E ι : Type} {r : E → ℝ} {f g : ℝ → E → ℂ} {ε C : ℝ}


def Small (r : E → ℝ) (f : ℝ → E → ℂ) :=
  Sep r f ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[≠] (0:ℝ), ∀ y, ‖f h y‖ ≤ C * |h| * r y ^ 2

theorem slow_linear {b : E → ℂ} (rp : ∀ y, 1 ≤ r y) (cn : 0 ≤ C)
    (hb : ∀ y, ‖b y‖ ≤ C * r y) : Slow r b := by
  intro ε e
  refine ⟨C/ε,by positivity,fun y => (hb y).trans ?_⟩
  have h1 : ε * r y ≤ exp (ε * r y ^ 2) := by
    have h := rp y
    exact (mul_le_mul_of_nonneg_left (by nlinarith : r y ≤ r y ^ 2) e.le).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
  apply le_of_eq_of_le _ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C/ε))
  field_simp; ring

end Envelope
end HD44.Six.Counts.SparseRank.Tiles
