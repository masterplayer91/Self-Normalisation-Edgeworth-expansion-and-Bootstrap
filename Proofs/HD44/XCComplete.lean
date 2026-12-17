import HD44.XCAssemble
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


theorem chart_bounds (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (b ρ : ℝ) :
    let T := locationCost η K
    ∃ A : ℝ, 1+4*M ≤ A ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
          ChartBounds P n F q a A ∧ padded η (a - tally n (popJet P n F q a)) ∧
          |q * (cut n (rowsOf F) q (a - tally n (popJet P n F q a))-q)| ≤ A := by
  let T := locationCost η K
  let D := Tilt.Jet.Score.price η T κ
  let R := relativeWindow η M K T κ D (stepSize η)
  have rp : 0 < R := relativeWindow_pos mn ep kp K T D (stepSize η)
  obtain ⟨A,ap,τ,tp,h⟩ := path_bounds ep mn kp ku (zero_lt_one.trans_le (one_location ep K)) b ρ
  refine ⟨chartPrice A T M η,(le_max_left _ _).trans (le_max_left _ _),min τ R,lt_min tp rp,?_⟩
  intro n p hn hp rate rs P law a ac q loc _ pos F fac
  obtain ⟨rt,rr⟩ := lt_min_iff.mp rate
  obtain ⟨_,tiny,_⟩ := window_bills mn ep (step_pos ep) rr
  exact assemble_bounds (zero_le_one.trans ap) ep mn kp ku law fac loc pos ac tiny rs
    (h n p rt P law a ac q loc pos F fac)

end HD44.Six.Counts.SparseRank.Pop
