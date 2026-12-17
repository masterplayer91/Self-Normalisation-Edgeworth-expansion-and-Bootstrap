import HD44.WZChartExpTaylor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {ι : Type} [Fintype ι]
open Uniform.Cubic (On extendI)
variable {Y : Rows n p} {q t η T : ℝ} {I : Finset (Fin p)} {θ : Vec p}
open scoped ContDiff

namespace ChartTaylor

theorem paired_sum (ht : On θ I) (v : I → ℝ) (f : Fin p → ℝ) :
    (∑ j, Uniform.Cubic.pair (θ j) (extendI I v j) * (f j : ℂ)) =
      ∑ j : I, Uniform.Cubic.pair (θ j) (v j) * (f j : ℂ) := by
  let g (j : Fin p) := Uniform.Cubic.pair (θ j) (extendI I v j) * (f j : ℂ)
  have hg (i : Fin p) (hi : i ∉ I) : g i = 0 := by
    simp [g,ht i hi,extendI,hi,Uniform.Cubic.pair]
  change (∑ j, g j) = _
  rw [show (∑ j,g j) = ∑ j ∈ I,g j from
    (sum_subset (subset_univ I) (fun i _ hi => hg i hi)).symm,
    ←Finset.sum_attach I g, Finset.attach_eq_univ]
  apply sum_congr rfl
  intro j _
  simp only [g,extendI,j.property,dif_pos]

theorem shiftP_id (Y : Rows n p) (q t : ℝ) (ht : On θ I) (v : I → ℝ) (i : Fin n) :
    shiftP Y q t I θ v i =
      -(∑ j : I, Uniform.Cubic.pair (θ j) (v j) *
        ((fderiv ℝ (TrialPoly.chart Y q t j) 0 (shiftArr Y i) : ℝ):ℂ)) := by
  rw [shiftP,scatter1_chart]
  exact congrArg Neg.neg (paired_sum ht v (fun j =>
    fderiv ℝ (TrialPoly.chart Y q t j) 0 (shiftArr Y i)))

theorem shiftQ_id (Y : Rows n p) (q t : ℝ) (ht : On θ I) (v : I → ℝ) (i l : Fin n) :
    shiftQ Y q t I θ v i l =
      -(∑ j : I, Uniform.Cubic.pair (θ j) (v j) *
        ((iteratedFDeriv ℝ 2 (TrialPoly.chart Y q t j) 0
          ![shiftArr Y i,shiftArr Y l] : ℝ):ℂ)) / 2 := by
  rw [shiftQ,scatter2_chart]
  exact congrArg (fun a : ℂ => -a / 2) (paired_sum ht v (fun j =>
    iteratedFDeriv ℝ 2 (TrialPoly.chart Y q t j) 0 ![shiftArr Y i,shiftArr Y l]))

theorem rem_id (Y : Rows n p) (q t : ℝ) (ht : On θ I) (v : I → ℝ)
    (i l : Fin n) (h k r : ℝ) :
    (chartExp Y q t I θ v (r • (h^2 • shiftArr Y i + k^2 • shiftArr Y l)) -
      ((r:ℂ) * ((h:ℂ)^2 * shiftP Y q t I θ v i + (k:ℂ)^2 * shiftP Y q t I θ v l) +
      (r:ℂ)^2 * ((h:ℂ)^4 * shiftQ Y q t I θ v i i +
        (h:ℂ)^2 * (k:ℂ)^2 * (shiftQ Y q t I θ v i l + shiftQ Y q t I θ v l i) +
        (k:ℂ)^4 * shiftQ Y q t I θ v l l))) / (r:ℂ)^2 =
      ∑ j : I, -Uniform.Cubic.pair (θ j) (v j) *
        (rem (TrialPoly.chart Y q t j) (h^2 • shiftArr Y i + k^2 • shiftArr Y l) r : ℂ) := by
  simp only [chartExp,shiftP_id Y q t ht,shiftQ_id Y q t ht,←sum_neg_distrib,sum_div,
    mul_sum,←sum_add_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [rem,TrialPoly.chart_center,quadratic_direction,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  push_cast
  ring

end ChartTaylor

end HD44.Six.Counts.SparseRank.Tiles
