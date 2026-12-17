import HD44.XLowJets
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


def term1 (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (i : Slot p) :=
  row1 P n α i + rowU P n α i
def term2 (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (i j : Slot p) :=
  row2 P n α i j + rowV P n α i j
theorem term_blend (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (j : ι → Slot p) (w : ι → ℂ) :
    carrierWave P n α * (pureMark P n α j w + thirdMark P n α j w) =
    qMark univ (carrierWave P n α * row0 P n α)
      (fun i => carrierWave P n α * term1 P n α (j i))
      (fun i l => carrierWave P n α * term2 P n α (j i) (j l)) w := by
  simp only [pureMark,thirdMark,term1,term2,qMark,mul_add,mul_zero,zero_add,mul_sum,
    sum_add_distrib,mul_left_comm (carrierWave P n α) (w _),
    mul_left_comm (carrierWave P n α) (w _ * w _)]
  ring

end HD44.Six.Counts.SparseRank.Pop
