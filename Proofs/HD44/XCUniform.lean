import HD44.XCSheets
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
open Tilt
open TrialPoly (Coord Arr)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {x : Slot p → ℝ} {D : Rows m p}

open Steps Tilt.Jet
open Osc.Cubic.Observed (Space)
open TrialPoly (horizontal firstBudget frame Arr Coord Spec basisVec covar marking marking_nn stretched)
open TrialPoly (pulse branching costPrice branching_lb branching_exponential pulse_sum_nn)
variable {H S B : ℝ} {D : Rows p p} {x₀ : Slot p → ℝ}

open TrialPoly (entryD)
def MassSmooth (n : ℕ) (f : (Slot p → ℝ) → ℝ) (x : Slot p → ℝ) (A : ℝ) :=
  ContDiffAt ℝ ∞ f x ∧ ∀ (k : ℕ), k ≤ 3 →
    √(Dsize n p) * (∑ u,|entryD f x (k+1) u|) ≤ A

theorem four_uniform (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (tp : 0 < T) (b ρ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
    {F : Mat p} {q a : ℝ} {D : Rows p p} {x₀ : Slot p → ℝ},
    Laws P M κ K b ρ → Factor P F → Location n p q T → Regime n p M κ →
    withinChart P n M (gram D) → Tilt.Central n D q η T a →
    Osc.Cubic.Observed.scatter P n x₀ = gram D → Canon.SlotCap P n x₀ →
    |correctionAt P n q a x₀| ≤ 1 →
    Tilt.Central n D q η T (a-correctionAt P n q a x₀) →
    ∀ j, MassSmooth n (movingFace P n q a j) x₀ A := by
  let Z := Jet.Frame.tenPrice (Canon.wordPrice η T (4/κ))
  let R := Counts.price K T (Z*fittedBase M T κ) + 1
  have ro : 1 ≤ R := le_add_of_nonneg_left (Real.exp_nonneg _)
  obtain ⟨Q,qn,hq⟩ := Canon.sheet_final ep tp (show 0 ≤ 4/κ by positivity) R ro
  let E := rankPrice M K T κ (TrialPoly.wordPrice η T (4/κ)) * √T
  let H := E+(1+T*(Q*R))
  let A := priceFirst (Winner.inverseCost η T) H (diagonalPrice η T) T
  refine ⟨max 1 A,le_max_left _ _,?_⟩
  intro n p hn hp P F q a D x₀ law fac loc reg cl h eq cap val h' j
  have c := rank4_zero mn kp ku law fac loc reg cl h' eq (TrialPoly.wordPrice_one _ _ _)
    (TrialPoly.observed_words mn kp law loc reg cl h')
  have rank : FourRank P n q a E x₀ := by
    unfold FourRank graphAt
    rw [level_exact eq]
    exact rank4_scale loc _ _ c.1 c.2
  have sheets := four_sheets mn kp ku law fac loc reg (Canon.wordPrice_one _ _ _) qn hq cl h eq cap
  have cor := four_correction_of_sheets eq h loc val (mul_nonneg qn (zero_le_one.trans ro)) sheets
  have r := four_from_parts eq h h' rank cor
  refine ⟨smooth_face eq h (block_regular h.gate.safeX h.reg)
    (event_regular h.gate.safeX h.reg) h' j, fun k hk => ?_⟩
  exact (four_horizontal law.std loc eq cl reg.cap h h' r j k hk).trans (le_max_right _ _)

end HD44.Six.Counts.SparseRank.Pop
