import EmpiricalGaussianPrepivot
import EmpiricalRankLaws
open MeasureTheory Set Real
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification

/-- Input to the sixth-moment reduction at a single fixed parent and sample size.
The tested Gaussian rank, its two local cdf corrections and every exceptional
or crossing event are evaluated on the same observed array. -/
def LocalSixthBound {n p : ℕ} [NeZero n] [NeZero p] (P : RowLaw p) (a C : ℝ) : Prop :=
  ∃ (R : Rows n p → LocalPair) (bad : Set (Rows n p)),
    (∀ x ∉ bad, (R x).valid (fun i : Fin n → Fin n => empiricalRank (selected x i))
      (fittedCubeCDF x (cubeRank (centered x))) a) ∧
    let μ := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    let H := fun x => cubeRank (centered x) (maximum .absolute x)
    let T := fun x => (R x).center a
    |μ.real {x | H x ≤ T x} - a| + μ.real bad +
      μ.real {x | |H x - T x| ≤ (R x).width} ≤ C / (n : ℝ)^2

/-- Conditional quantitative reduction of Theorem 3.4, with a uniform constant
chosen before n, the row law and the level. LocalSixthBound is an analytic input. -/
theorem prepivot_rate_from_local_inputs (p : ℕ) [NeZero p] {η M κ K b ρ C : ℝ}
    (ep : 0 < η) (el : η ≤ 1/2) (cp : 0 < C)
    (localInputs : ∀ (n : ℕ) [NeZero n] (P : RowLaw p), standardRows P →
      momentBound P 6 M → spectralBounds P κ K → liftGap P 4 b ρ →
      ∀ a ∈ Icc η (1-η), LocalSixthBound (n:=n) P a C) :
    FixedEmpiricalRate p (fun _ _ => prepivot) 6 2 η M κ K b ρ 4 := by
  refine ⟨C,cp,?_⟩
  intro n _ P std mom spec gap
  unfold uniformError
  apply csSup_le
  · exact (Set.nonempty_Icc.mpr (by linarith)).image _
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨R,bad,fit,est⟩ := localInputs n P std mom spec gap a ha
    have e := (gaussian_prepivot_coverage P a (ep.trans_le ha.1) (by linarith [ha.2])
      R bad fit).trans est
    simpa only [Real.rpow_two] using e
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.prepivot_rate_from_local_inputs
