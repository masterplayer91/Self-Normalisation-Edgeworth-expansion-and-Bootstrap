import SelfNormalized.Section817CalBias

open Real MeasureTheory Set Filter
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Bridge
open DoubleWild
set_option maxHeartbeats 1800000

variable {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    {a b η c : ℝ}

/-- Refitting error after centering by the proposed signed bias. It is
evaluated at a *single* rank of the observed sample. -/
def localWidth (c : ℝ) (x : Rows n p) :=
  max (biasWeak ν x (outerRank ν x) - c) (c - biasStrict ν x (outerRank ν x))

def localStrip (η a c : ℝ) : Set (Rows n p) :=
  {y | outerRank ν y ∈ Icc (η/2) (1-η/2) ∧
       |outerRank ν y - (a-c)| ≤ localWidth ν c y}

theorem local_bias_eq (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (pos : 0 < outerRank ν x) :
    biasWeak ν x (outerRank ν x) = weakSecondRank ν x - outerRank ν x ∧
    biasStrict ν x (outerRank ν x) = strictSecondRank ν x - outerRank ν x := by
  have top : outerRank ν x ≤ 1 := measureReal_le_one
  unfold biasWeak biasStrict
  rw [signedCross_eq _ (measurableSet_lt (refittedRank_meas ν x) measurable_const)
        (measurableSet_lt (frozenRank_meas ν x) measurable_const),
      signedCross_eq _ (measurableSet_le (refittedRank_meas ν x) measurable_const)
        (measurableSet_le (frozenRank_meas ν x) measurable_const),
      frozen_uniform ν x ac ok pos top, frozen_uniform_le ν x ac ok pos.le top]
  exact ⟨rfl,rfl⟩

/-- Pointwise equality off a local rank strip. No requirement of a
high-probability uniform bound for the conditional calibration error. -/
theorem localized_decision (ac : (ν : Measure ℝ) ≪ volume) (ok : nonflat x)
    (ep : 0 < η) (eu : η < 1) (bl : η/2 < a-c) (bu : a-c < 1-η/2)
    (out : x ∉ localStrip ν η a c) :
    x ∈ doubleTest ν η a ↔ score x ≤ quantile (fitCDF ν x) (a-c) := by
  have bp := (half_pos ep).trans bl
  have bt := bu.le.trans (sub_le_self _ (half_pos ep).le)
  constructor
  · intro h
    apply rank_accept ν x bt
    change outerRank ν x < a-c
    rcases accept_strict_second ν x ep eu h with low | ⟨high,z⟩
    · exact low.trans_lt bl
    by_contra! ge
    have ll := bl.le.trans ge
    have eqn := (local_bias_eq ν x ac ok ((half_pos ep).trans_le ll)).2
    apply out
    refine ⟨⟨ll, high⟩, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr ge)]
    unfold localWidth
    rw [eqn]
    exact le_trans (by linarith only [z] : outerRank ν x - (a-c) ≤
      c - (strictSecondRank ν x - outerRank ν x)) (le_max_right _ _)
  · intro h
    have ub : outerRank ν x ≤ a-c := accept_rank ν x bp h
    apply weak_second_accept ν x ep eu
    rcases lt_or_ge (outerRank ν x) (η/2) with low|low
    · exact Or.inl low
    refine Or.inr ⟨ub.trans_lt bu, ?_⟩
    by_contra! ge
    have eqn := (local_bias_eq ν x ac ok ((half_pos ep).trans_le low)).1
    apply out
    refine ⟨⟨low, ub.trans bu.le⟩, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr ub)]
    unfold localWidth
    rw [eqn]
    exact le_trans (by linarith only [ge] : -(outerRank ν x - (a-c)) ≤
      weakSecondRank ν x - outerRank ν x - c) (le_max_left _ _)

/-- Localized cancellation identity at any signed center. The only
nonlocal exception (a constant parent column) is paid for explicitly.
The residual is a strip probability instead of a global large-deviation
bound on the estimated correction. -/
theorem double_localized [NeZero n] {M κ K H : ℝ}
    (P : ProbabilityMeasure (Vec p)) (data : dataClass P M κ K)
    (ho : 1 ≤ H) (loss : M/H^2 ≤ 1/8) (ac : (ν : Measure ℝ) ≪ volume)
    (ep : 0 < η) (eu : η < 1) (bl : η/2 < a-c) (bu : a-c < 1-η/2) :
    |doubleCoverage (n:=n) P ν η a - a -
      ((coverage (n:=n) P ν (a-c) - (a-c)) - c)| ≤
      (8192 * (H^2)^2 + 6) * rateR n p + (sample P n).real (localStrip ν η a c) := by
  let μ := sample P n
  let E := {x : Rows n p | ¬ nonflat x} ∪ localStrip ν η a c
  let D : Set (Rows n p) := doubleTest ν η a
  let S := {y : Rows n p | score y ≤ quantile (fitCDF ν y) (a-c)}
  have price : μ.real E ≤ (8192 * (H^2)^2 + 6) * rateR n p + μ.real (localStrip ν η a c) :=
    (measureReal_union_le ..).trans (add_le_add (nonflat_price P ho loss data) le_rfl)
  have same (y : Rows n p) (hy : y ∉ E) : y ∈ D ↔ y ∈ S :=
    localized_decision ν y ac (Classical.byContradiction fun h => hy (Or.inl h))
      ep eu bl bu (fun h => hy (Or.inr h))
  have lo : S ⊆ D ∪ E :=
    fun y hy => or_iff_not_imp_right.mpr fun out => (same y out).mpr hy
  have hi : D ⊆ S ∪ E :=
    fun y hy => or_iff_not_imp_right.mpr fun out => (same y out).mp hy
  have l : μ.real S ≤ μ.real D + μ.real E :=
    (measureReal_mono lo).trans (measureReal_union_le ..)
  have u : μ.real D ≤ μ.real S + μ.real E :=
    (measureReal_mono hi).trans (measureReal_union_le ..)
  change |μ.real D - a - (μ.real S - (a-c) - c)| ≤ _
  exact le_trans (abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩) price

end OrdinaryWildThreeHalves.Section811.Bridge
