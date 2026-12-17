import SelfNormalized.Section823RunBracket
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

variable [NeZero p] {A B η a : ℝ}

omit [NeZero p] in
private theorem compare_outside (Q : Measure (Rows n p)) [IsFiniteMeasure Q]
    (S T E : Set (Rows n p)) (same : ∀ x, x ∉ E → (x ∈ S ↔ x ∈ T)) :
    |Q.real S - Q.real T| ≤ Q.real E := by
  have st : S \ T ⊆ E := by
    intro x hx
    by_contra bad
    exact hx.2 ((same x bad).mp hx.1)
  have ts : T \ S ⊆ E := by
    intro x hx
    by_contra bad
    exact hx.2 ((same x bad).mpr hx.1)
  apply abs_sub_le_iff.mpr
  exact ⟨(le_measureReal_diff (measure_ne_top _ _)).trans (measureReal_mono st),
    (le_measureReal_diff (measure_ne_top _ _)).trans (measureReal_mono ts)⟩

/-- The comparison uses rank units throughout, so even extrapolated
levels beyond [0,1] need no clipping or endpoint conventions. -/
theorem two_run_same_off_strip (x : Rows n p) (h₀ h₁ : ℝ → ℝ) {w : ℝ}
    (ep : 0 < η) (eu : η < 1/2) (cent : a ∈ Icc η (1-η))
    (an : 0 ≤ A) (bn : 0 ≤ B) (wp : 0 < w) (sm : w ≤ fitRadius η A B)
    (fit : RankExpansion x η a w A B h₀ h₁)
    (outside : cutoffCost A B*w < |rawRank x - (a - (h₀ a + h₁ a))|) :
    twoRun runOneLaw runTwoLaw x a ↔ rawRank x ≤ a - (h₀ a + h₁ a) := by
  obtain ⟨lo, hi⟩ := abs_le.mp (run_cutoff_of_cdfs x h₀ h₁ ep eu cent an bn wp sm fit)
  unfold twoRun
  rcases lt_abs.mp outside with h | h
  · exact iff_of_false (by linarith) (by linarith)
  · exact iff_of_true (by linarith) (by linarith)

/-- Two CDFs, one common data sample. The large-width exception is paid
by a sixth-moment bound. The CDF failure and strip terms are probabilities
in the original data experiment, with no independence approximation.
The bounds apply to outer probabilities even for nonmeasurable exceptional sets. -/
theorem two_run_comparison [NeZero n] (P : RowLaw p) (M : ℝ)
    (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2) (cent : a ∈ Icc η (1-η))
    (an : 0 ≤ A) (bn : 0 ≤ B) (h₀ h₁ : Rows n p → ℝ → ℝ) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a -
        Q.real {x | rawRank x ≤ a - (h₀ x a + h₁ x a)}| ≤
      ((1+p*M)/fitRadius η A B)/(n:ℝ)^2 +
      Q.real {x | sixthWidth x ≤ fitRadius η A B ∧
        ¬ RankExpansion x η a (sixthWidth x) A B (h₀ x) (h₁ x)} +
      Q.real {x | |rawRank x - (a - (h₀ x a + h₁ x a))| ≤ cutoffCost A B * sixthWidth x} := by
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  let S := {x : Rows n p | twoRun runOneLaw runTwoLaw x a}
  let T := {x | rawRank x ≤ a - (h₀ x a + h₁ x a)}
  let U := {x : Rows n p | fitRadius η A B ≤ sixthWidth x}
  let V := {x | sixthWidth x ≤ fitRadius η A B ∧
      ¬ RankExpansion x η a (sixthWidth x) A B (h₀ x) (h₁ x)}
  let W := {x | |rawRank x - (a - (h₀ x a + h₁ x a))| ≤ cutoffCost A B * sixthWidth x}
  have same (x) (outside : x ∉ U ∪ V ∪ W) : x ∈ S ↔ x ∈ T := by
    have sm : sixthWidth x ≤ fitRadius η A B :=
      (lt_of_not_ge (fun h => outside (Or.inl (Or.inl h)))).le
    have fit : RankExpansion x η a (sixthWidth x) A B (h₀ x) (h₁ x) := by
      by_contra fail
      exact outside (Or.inl (Or.inr ⟨sm, fail⟩))
    exact two_run_same_off_strip x (h₀ x) (h₁ x) ep eu cent an bn
      (sixthWidth_pos x) sm fit (lt_of_not_ge fun h => outside (Or.inr h))
  have large : Q.real U ≤ _ := sixthWidth_tail (n:=n) P M hm (fitRadius_pos ep an bn)
  exact (compare_outside Q S T _ same).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_union_le ..).trans (add_le_add large le_rfl)) le_rfl))

/-- Signed mass gained and lost as a random correction is subtracted
from a fixed nominal rank. Endpoint ties are always assigned explicitly. -/
def rankMove (P : RowLaw p) (a : ℝ) (h : Rows n p → ℝ) : ℝ :=
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  Q.real {x | a < rawRank x ∧ rawRank x ≤ a - h x} -
    Q.real {x | a - h x < rawRank x ∧ rawRank x ≤ a}

theorem rankMove_identity (P : RowLaw p) (a : ℝ) (h : Rows n p → ℝ) (meas : Measurable h) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    Q.real {x | rawRank x ≤ a - h x} = Q.real {x | rawRank x ≤ a} + rankMove P a h := by
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  let S := {x : Rows n p | rawRank x ≤ a}
  let T := {x | rawRank x ≤ a - h x}
  have ms : MeasurableSet S := measurableSet_le raw_rank_measurable measurable_const
  have mt : MeasurableSet T := measurableSet_le raw_rank_measurable (measurable_const.sub meas)
  have e : rankMove P a h = Q.real (T \ S) - Q.real (S \ T) := by
    have gain : {x | a < rawRank x ∧ rawRank x ≤ a - h x} = T \ S := by
      ext x; simp [T, S, and_comm]
    have loss : {x | a - h x < rawRank x ∧ rawRank x ≤ a} = S \ T := by
      ext x; simp [T, S, and_comm]
    unfold rankMove
    dsimp only
    rw [gain, loss]
  change Q.real T = Q.real S + rankMove P a h
  rw [e, measureReal_diff' ms, measureReal_diff' mt, union_comm T S]
  ring

/-- Cancellation on the population side. D is the leading raw CDF
coefficient, including its normalization. It has the opposite sign in the
signed strip expansion. No probability involving the fitted test is an input. -/
theorem fitted_bias (P : RowLaw p) (a : ℝ) (h : Rows n p → ℝ)
    (meas : Measurable h) (D : ℝ) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    |Q.real {x | rawRank x ≤ a - h x} - a| ≤
      |Q.real {x | rawRank x ≤ a} - (a + D)| + |rankMove P a h + D| := by
  dsimp only
  rw [rankMove_identity P a h meas]
  have arith (y z : ℝ) : |y + z - a| ≤ |y - (a + D)| + |z + D| := by
    rw [show y + z - a = (y - (a + D)) + (z + D) by ring]
    exact abs_add_le ..
  exact arith _ _

/-- Explicit finite-sample ledger. The two population inputs are an
unshifted CDF error and the error in a signed, local level displacement.
All four terms on the right may be bounded separately. -/
theorem two_run_pointwise [NeZero n] (P : RowLaw p) (M : ℝ)
    (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2) (cent : a ∈ Icc η (1-η))
    (an : 0 ≤ A) (bn : 0 ≤ B) (h₀ h₁ : Rows n p → ℝ → ℝ)
    (meas : Measurable fun x => h₀ x a + h₁ x a) (D : ℝ) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a - a| ≤
      ((1+p*M)/fitRadius η A B)/(n:ℝ)^2 +
      Q.real {x | sixthWidth x ≤ fitRadius η A B ∧
        ¬ RankExpansion x η a (sixthWidth x) A B (h₀ x) (h₁ x)} +
      Q.real {x | |rawRank x - (a - (h₀ x a + h₁ x a))| ≤ cutoffCost A B * sixthWidth x} +
      (|Q.real {x | rawRank x ≤ a} - (a + D)| +
        |rankMove P a (fun x => h₀ x a + h₁ x a) + D|) := by
  exact (abs_sub_le _ _ _).trans (add_le_add
    (two_run_comparison P M hm ep eu cent an bn h₀ h₁)
    (fitted_bias P a _ meas D))

end SelfNormalized.TwoRunBounds
end
