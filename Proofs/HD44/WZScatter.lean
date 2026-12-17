import HD44.WYRowsDef
import HD44.WZChartDef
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

theorem mixed_expand (f : (ι → ℝ) → ℝ) (y : ι → ℝ) (k : ℕ) (x : Fin k → ι → ℝ) :
    iteratedFDeriv ℝ k f y x =
      ∑ u : Fin k → ι, entryD f y k u * ∏ i,x i (u i) := by
  have eq (i : Fin k) : x i = ∑ j : ι, x i j • basisVec j := by
    funext r
    simp [Finset.sum_apply,basisVec,mul_ite]
  let D := iteratedFDeriv ℝ k f y
  refine (congrArg D (funext eq)).trans ?_
  rw [D.map_sum (α:=fun _ => ι) (fun i j => x i j • basisVec j)]
  apply sum_congr rfl
  intro g _
  rw [D.map_smul_univ (fun i => x i (g i)) (fun i => basisVec (g i)),smul_eq_mul,mul_comm]
  rfl

private theorem faceCoef_expand (n : ℕ) [NeZero n] (a : Fin p → ι → ℝ) (θ d : Vec p) (i : ι) :
    MarkLF.faceCoef n a θ d 1 i =
      -(∑ j, Uniform.Cubic.pair (θ j) (d j) * ((a j i / √(Dsize n p) : ℝ):ℂ)) := by
  simp only [MarkLF.faceCoef,Uniform.Cubic.contract,Uniform.Cubic.pair,
    Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_sum]
  rw [mul_sum,mul_sum,sum_mul,←sum_add_distrib,←sum_neg_distrib]
  apply sum_congr rfl
  intro j _
  push_cast
  ring

private theorem expand_one (f : TrialPoly.Arr p → ℝ) (v : TrialPoly.Arr p) :
    fderiv ℝ f 0 v = ∑ u : Fin 1 → Coord p, entryD f 0 1 u * v (u 0) := by
  simpa only [iteratedFDeriv_one_apply, Fin.prod_univ_one] using diag_expand f 0 v 1

private theorem expand_two (f : TrialPoly.Arr p → ℝ) (v w : TrialPoly.Arr p) :
    iteratedFDeriv ℝ 2 f 0 ![v,w] =
      ∑ u : Fin 2 → Coord p, entryD f 0 2 u * (v (u 0) * w (u 1)) := by
  simpa only [Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one]
    using mixed_expand f 0 2 ![v,w]

theorem scatter1_chart (Y : Rows n p) (q t : ℝ) (θ d : Vec p) (i : Fin n) :
    scatter1 Y (MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ d 1) i =
      -(∑ j, Uniform.Cubic.pair (θ j) (d j) *
        ((fderiv ℝ (TrialPoly.chart Y q t j) 0 (shiftArr Y i) : ℝ):ℂ)) := by
  have hp := (Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))).ne'
  simp only [scatter1,faceCoef_expand,neg_mul,sum_mul,sum_neg_distrib]
  rw [sum_comm]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [expand_one,Complex.ofReal_sum,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [coefficients,div_right_comm,mul_div_cancel_left₀ _ hp]
  simp only [shiftArr,quadMark]
  push_cast
  ring

theorem scatter2_chart (Y : Rows n p) (q t : ℝ) (θ d : Vec p) (i l : Fin n) :
    scatter2 Y (MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) θ d 1) i l =
      -(∑ j, Uniform.Cubic.pair (θ j) (d j) *
        ((iteratedFDeriv ℝ 2 (TrialPoly.chart Y q t j) 0
          ![shiftArr Y i,shiftArr Y l] : ℝ):ℂ)) / 2 := by
  have hp := (Real.sqrt_pos.mpr (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))).ne'
  simp only [scatter2,faceCoef_expand,neg_mul,sum_mul,sum_neg_distrib]
  rw [sum_comm,neg_div,sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [expand_two,Complex.ofReal_sum,mul_sum,sum_div]
  apply sum_congr rfl
  intro u _
  rw [coefficients,div_right_comm,mul_div_cancel_left₀ _ hp]
  simp only [shiftArr,quadMark]
  push_cast
  ring

end HD44.Six.Counts.SparseRank.Tiles
