import SelfNormalized.Section817CalTransport

open Real MeasureTheory Set Filter
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1800000

variable {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {a b d η r c : ℝ}

/-- Strict and weak versions of the *signed* refitting bias. -/
def biasStrict (b : ℝ) := signedCross (sample ν n) {w | refittedRank ν x w < b}
  {w | frozenRank ν x w < b}
def biasWeak (b : ℝ) := signedCross (sample ν n) {w | refittedRank ν x w ≤ b}
  {w | frozenRank ν x w ≤ b}

theorem signed_calibration (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (bp : 0 < b) (bu : b ≤ 1) :
    biasStrict ν x b ≤ calib ν x b - b ∧ calib ν x b - b ≤ biasWeak ν x b := by
  unfold biasStrict biasWeak
  rw [signedCross_eq _ (measurableSet_lt (refittedRank_meas ν x) measurable_const)
        (measurableSet_lt (frozenRank_meas ν x) measurable_const),
      signedCross_eq _ (measurableSet_le (refittedRank_meas ν x) measurable_const)
        (measurableSet_le (frozenRank_meas ν x) measurable_const),
      frozen_uniform ν x ac ok bp bu, frozen_uniform_le ν x ac ok bp.le bu]
  obtain ⟨l,u⟩ := calib_rank_sandwich ν x bp bu
  exact ⟨sub_le_sub_right l _,sub_le_sub_right u _⟩

/-- A deterministic centering c, such as a candidate skewness correction,
is removed on both sides. The two exceptional probabilities involve only
the refitting rank crossings at *deterministic* levels. -/
theorem double_signed_bias_bound [NeZero n] {M κ K H : ℝ}
    (P : ProbabilityMeasure (Vec p)) (data : dataClass P M κ K)
    (ho : 1 ≤ H) (loss : M/H^2 ≤ 1/8)
    (ac : (ν : Measure ℝ) ≪ volume) (ep : 0 < η)
    (rn : 0 ≤ r) (bl : η/2 ≤ a-c-r) (du : a-c+r ≤ 1-η/2) :
    let b := a-c-r
    let d := a-c+r
    let exceptional := {x : Rows n p | c+r ≤ biasWeak ν x b ∨ biasStrict ν x d < c-r}
    let cost := (8192 * (H^2)^2 + 6) * rateR n p + (sample P n).real exceptional
    (coverage (n:=n) P ν b - b - c) - r - cost ≤ doubleCoverage (n:=n) P ν η a - a ∧
    doubleCoverage (n:=n) P ν η a - a ≤ (coverage (n:=n) P ν d - d - c) + r + cost := by
  intro b d exceptional cost
  let μ := sample P n
  let E := {x : Rows n p | ¬ nonflat x} ∪ exceptional
  let D : Set (Rows n p) := doubleTest ν η a
  let S := fun t => {y : Rows n p | score y ≤ quantile (fitCDF ν y) t}
  have price : μ.real E ≤ cost :=
    (measureReal_union_le ..).trans (add_le_add (nonflat_price P ho loss data) le_rfl)
  have bd : b ≤ d := by unfold b d; linarith
  have bp : 0 < b := (half_pos ep).trans_le bl
  have d1 : d ≤ 1 := du.trans (sub_le_self _ (half_pos ep).le)
  have shift (y : Rows n p) (hy : y ∉ E) :
      b ≤ calibLevel ν η y a ∧ calibLevel ν η y a ≤ d := by
    have ok : nonflat y := Classical.byContradiction fun h => hy (Or.inl h)
    have l : biasWeak ν y b < c+r := lt_of_not_ge fun h => hy (Or.inr (Or.inl h))
    have u : c-r ≤ biasStrict ν y d := le_of_not_gt fun h => hy (Or.inr (Or.inr h))
    have u' := (signed_calibration ν y ac ok bp (bd.trans d1)).2
    have l' := (signed_calibration ν y ac ok (bp.trans_le bd) d1).1
    refine double_bracket ν y ep bl bd du ?_ ?_
    · unfold b at l u' ⊢; linarith
    · unfold d at u l' ⊢; linarith
  have lo : S b ⊆ D ∪ E := by
    intro y hy
    by_cases bad : y ∈ E
    · exact Or.inr bad
    · obtain ⟨h₁,h₂⟩ := shift y bad
      exact Or.inl (le_trans hy (quantile_fitCDF_mono ν y bp h₁ (h₂.trans d1)))
  have hi : D ⊆ S d ∪ E := by
    intro y hy
    by_cases bad : y ∈ E
    · exact Or.inr bad
    · obtain ⟨h₁,h₂⟩ := shift y bad
      exact Or.inl (le_trans hy (quantile_fitCDF_mono ν y (bp.trans_le h₁) h₂ d1))
  have l : μ.real (S b) ≤ μ.real D + cost :=
    ((measureReal_mono lo).trans (measureReal_union_le ..)).trans (add_le_add le_rfl price)
  have u : μ.real D ≤ μ.real (S d) + cost :=
    ((measureReal_mono hi).trans (measureReal_union_le ..)).trans (add_le_add le_rfl price)
  change (μ.real (S b)-b-c)-r-cost ≤ μ.real D-a ∧ μ.real D-a ≤ (μ.real (S d)-d-c)+r+cost
  unfold b d at *
  constructor <;> linarith only [l,u]

end OrdinaryWildThreeHalves.Section811.Bridge
