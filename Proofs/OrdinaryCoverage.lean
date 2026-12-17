import EmpiricalRankLaws
open MeasureTheory Set Real
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open Experiments EmpiricalCalibration FiniteEmpiricalQuantile

/-- The two empirical probabilities may be evaluated at different data-dependent
cutoffs. This reduction retains the crossing on the original product space. -/
theorem direct_coverage_bracket {n p : ℕ} [NeZero n] [NeZero p] (P : RowLaw p)
    (s : Target) (a : ℝ) (ha : 0 < a) (ha' : a ≤ 1)
    (q w : Rows n p → ℝ) (bad : Set (Rows n p))
    (lower : ∀ x ∉ bad, empirical x {y | maximum s y ≤ q x - w x} < a)
    (upper : ∀ x ∉ bad, a ≤ empirical x {y | maximum s y ≤ q x + w x}) :
    let μ := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    |coverage P (empiricalSingle (n:=n) s) a - a| ≤
      |μ.real {x | maximum s x ≤ q x} - a| + μ.real bad +
        μ.real {x | |maximum s x - q x| ≤ w x} := by
  classical
  intro μ
  let E := {x : Rows n p | empiricalSingle s x a}
  let F := {x : Rows n p | maximum s x ≤ q x}
  let S := {x : Rows n p | |maximum s x - q x| ≤ w x}
  have same (x : Rows n p) (good : x ∉ bad) (away : x ∉ S) : x ∈ E ↔ x ∈ F := by
    let v := fun i : Fin n → Fin n => maximum s (selected x i)
    have lo : q x - w x < left v a := (lt_left_iff v _ ha ha').2 (lower x good)
    have hi : left v a ≤ q x + w x := (left_le_iff v _ ha ha').2 (upper x good)
    change maximum s x ≤ left v a ↔ maximum s x ≤ q x
    change ¬ |maximum s x - q x| ≤ w x at away
    rcases le_or_gt (maximum s x) (q x) with h | h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at away
      exact iff_of_true (by linarith) h
    · rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at away
      exact iff_of_false (by linarith) (not_le_of_gt h)
  have le1 : E ⊆ F ∪ (bad ∪ S) := by
    intro x hx
    by_cases b : x ∈ bad
    · exact Or.inr (Or.inl b)
    by_cases c : x ∈ S
    · exact Or.inr (Or.inr c)
    exact Or.inl ((same x b c).mp hx)
  have le2 : F ⊆ E ∪ (bad ∪ S) := by
    intro x hx
    by_cases b : x ∈ bad
    · exact Or.inr (Or.inl b)
    by_cases c : x ∈ S
    · exact Or.inr (Or.inr c)
    exact Or.inl ((same x b c).mpr hx)
  have eb : μ.real E ≤ μ.real F + (μ.real bad + μ.real S) :=
    (measureReal_mono le1).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  have fb : μ.real F ≤ μ.real E + (μ.real bad + μ.real S) :=
    (measureReal_mono le2).trans ((measureReal_union_le ..).trans (add_le_add_left (measureReal_union_le ..) _))
  change |μ.real E - a| ≤ |μ.real F - a| + μ.real bad + μ.real S
  refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith only [eb,fb,abs_le.mp (le_refl |μ.real F-a|)]

open Specification in
/-- Stronger third-moment target used in the revised manuscript. -/
def thirdMomentRate (p : ℕ) [NeZero p] (η M κ K : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) [NeZero n] (P : RowLaw p), standardRows P →
    momentBound P 3 M → spectralBounds P κ K →
      uniformError P (empiricalSingle (n:=n) .upper) η ≤ C / sqrt (n : ℝ)

open Specification in
theorem ordinary_rate_from_brackets (p : ℕ) [NeZero p] {η M κ K C : ℝ}
    (ep : 0 < η) (el : η ≤ 1/2) (cp : 0 < C)
    (inputs : ∀ (n : ℕ) [NeZero n] (P : RowLaw p),
      standardRows P → momentBound P 3 M → spectralBounds P κ K →
      ∀ a ∈ Icc η (1-η), ∃ (q w : Rows n p → ℝ) (bad : Set (Rows n p)),
        (∀ x ∉ bad, empirical x {y | maximum .upper y ≤ q x - w x} < a) ∧
        (∀ x ∉ bad, a ≤ empirical x {y | maximum .upper y ≤ q x + w x}) ∧
        let μ := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
        |μ.real {x | maximum .upper x ≤ q x} - a| + μ.real bad +
          μ.real {x | |maximum .upper x - q x| ≤ w x} ≤ C / sqrt (n : ℝ)) :
    thirdMomentRate p η M κ K := by
  refine ⟨C,cp,?_⟩
  intro n _ P std mom sp
  unfold uniformError
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith)).image _
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨q,w,bad,lo,hi,bud⟩ := inputs n P std mom sp a ha
    exact (direct_coverage_bracket P .upper a (ep.trans_le ha.1) (by linarith [ha.2])
      q w bad lo hi).trans bud

end SelfNormalized.EmpiricalOrdinary
#print axioms SelfNormalized.EmpiricalOrdinary.ordinary_rate_from_brackets
