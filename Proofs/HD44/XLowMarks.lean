import HD44.XTerms
import HD44.XHRaw
import HD44.XHE
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]

open TrialPoly (covar)
variable {α : Fin p → ℂ} {β : Slot p → ℂ} {j' : ι → Slot p} {w : ι → ℂ}


theorem low_marks {u : ℝ} (low : LowJets P n (numArg n θ d) u)
    (ι : Type) [Fintype ι] (hc : Fintype.card ι ≤ 3) (j : ι → Slot p) :
    let α := numArg n θ d
    let W := carrierWave P n α
    let B := ‖W‖*scalarCost*u^4
    let m := (marked P n θ d j + marked P n (-θ) (-d) j)/2
    (univ = (∅ : Finset ι) → ‖m - W * row0 P n α‖ ≤ B) ∧
    (∀ i, univ = {i} → ‖m - W * term1 P n α (j i)‖ ≤ B) ∧
    (∀ i l, univ = {i,l} → i ≠ l →
        ‖m - (W*term2 P n α (j i) (j l) + W*term2 P n α (j l) (j i))‖ ≤ B) ∧
    (3 ≤ Fintype.card ι → ‖m‖ ≤ B) := by
  intro α W B m
  have b (z : ι → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
      ‖(∫ X, evenWave P n θ d X * Complex.exp (∑ i,z i*(centered P X (j i):ℂ)) ∂sample P n) -
      qMark univ (W * row0 P n α) (fun i => W*term1 P n α (j i))
        (fun i l => W*term2 P n α (j i) (j l)) z‖ ≤ B := by
    rw [evenWave_factor,←term_blend]
    exact (low ι hc j z hz).1
  have h := qMark_extract (sample P n) univ (evenWave_bdd P n θ d)
    (fun i => centered_bdd P n (j i)) b
  rw [evenWave_marked,card_univ] at h
  exact h

end HD44.Six.Counts.SparseRank.Pop
