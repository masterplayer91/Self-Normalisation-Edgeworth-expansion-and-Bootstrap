/-
  The sieve correlation field `hcorr` of the retained factory, on the kept set `kfSel`.

  A column kept by `kfSel c₀ c₁ x` is unmarked in the parent sample, so every parent entry is at
  most the top cutoff `τ = c₁ √n / √D`; then `hcorr_of_events` applies on the parent event
  `corrEvent` and the multiplier event `wCorrEvent` over the unmarked columns.
-/
import SelfNormalized.Section814DoubleDel
import SelfNormalized.Section814WeightCorr

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ}

/-- The top cutoff of `omittedColumn`. -/
def topCut (n p : ℕ) (c₁ : ℝ) : ℝ := c₁ * Real.sqrt n / Real.sqrt (logSize n p)

theorem abs_le_of_unmarked {p : ℕ} {c₁ : ℝ} {x : Rows n p} {j : Fin p}
    (hj : j ∈ unmarkedSel c₁ x) (i : Fin n) : |x i j| ≤ topCut n p c₁ := by
  classical
  have hno : x ∉ omittedColumn c₁ j := by simpa [unmarkedSel] using hj
  by_contra hlt
  push_neg at hlt
  apply hno
  show omitted _ _ _ _ _
  left
  have h1 : hit (topCut n p c₁) (x i j) = 1 := by unfold hit; rw [if_pos hlt]
  calc (1 : ℝ) = hit (topCut n p c₁) (x i j) := h1.symm
    _ ≤ ∑ i', hit (topCut n p c₁) (x i' j) :=
        Finset.single_le_sum (f := fun i' => hit (topCut n p c₁) (x i' j))
          (fun i' _ => by unfold hit; dsimp only; split_ifs <;> norm_num) (Finset.mem_univ i)

/-- **The `hcorr` field on `kfSel`.** -/
theorem hcorr_kf {p : ℕ} (P : ProbabilityMeasure (Vec p)) {M κ K M₆ : ℝ}
    (data : dataClass6 P M κ K M₆) (hn : 0 < n) {c₀ c₁ δ h r : ℝ}
    (hτ : 0 < topCut n p c₁) (x : Rows n p) (hx : x ∈ corrEvent P (topCut n p c₁) δ)
    (hη₁ : (δ + 4 * M₆ / topCut n p c₁ ^ 4) + (δ + M₆ / topCut n p c₁ ^ 5) ^ 2 ≤ 1 / 2)
    (w : Vec n) (hw : w ∈ wCorrEvent x (unmarkedSel c₁ x) h r)
    (hη₂ : h / 2 + (r / Real.sqrt n) ^ 2 ≤ 1 / 2)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j, (∑ l, A i l * A j l) = WildCountSupport.Specification.correl P i j) :
    ∀ j ∈ kfSel c₀ c₁ x (resample x w), ∀ l ∈ kfSel c₀ c₁ x (resample x w),
      |corrS (resample x w) j l - ∑ a, A j a * A l a| ≤
        4 * ((δ + 4 * M₆ / topCut n p c₁ ^ 4) + (δ + M₆ / topCut n p c₁ ^ 5) ^ 2) +
          4 * (h / 2 + (r / Real.sqrt n) ^ 2) := by
  intro j hj l hl
  exact hcorr_of_events P data hn hτ x hx (unmarkedSel c₁ x)
    (fun j hj i => abs_le_of_unmarked hj i) hη₁ w hw hη₂ A (fun j l => fac j l)
    j (inter_subset_right hj) l (inter_subset_right hl)

end Section811
end OrdinaryWildThreeHalves
