import HD44.WXRow
import HD44.GradeRate
import HD44.JointTails
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Base (sample)
variable {a v : Fin n → ℂ} {u : Fin n → ℝ} {r : ℝ}

theorem fitted_row_scale {x y : ℂ} {b w : ℝ} (hw : |w| ≤ 4)
    (ax : 4*‖x‖ ≤ b) (vy : 17*‖y‖ ≤ b^2) :
    ‖fittedX x w‖ ≤ b ∧ ‖fittedY y w‖ ≤ b^2 := by
  have p : ‖(w:ℂ)‖ ≤ 4 := by rwa [Complex.norm_real,Real.norm_eq_abs]
  constructor
  · rw [fittedX,norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right p (norm_nonneg _)).trans ax
  · have e : ‖(w:ℂ)^2-1‖ ≤ 17 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_pow,norm_one]
      linarith only [pow_le_pow_left₀ (norm_nonneg _) p 2]
    rw [fittedY,norm_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right e (norm_nonneg _)).trans vy

theorem fitted_row_graded {x y : ℂ} {b : ℝ} (hv : ν = W₁ ∨ ν = W₂)
    (bp : 0 < b) (bu : b ≤ 1/2) (ax : 4*‖x‖ ≤ b) (vy : 17*‖y‖ ≤ b^2) :
    Graded (ν:Measure ℝ) (fittedX x) (fittedY y) 0 0 (fun _ => b) b 1 ∧
    (∀ᵐ w ∂(ν:Measure ℝ), ‖-fittedX x w + fittedY y w + -(0:ℂ) + 0‖ ≤ 1) := by
  have wt : Weight ν := by
    rcases hv with rfl|rfl
    · exact Wild45.weight1
    · exact Wild45.weight2
  have supp : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ 4 := by
    rcases hv with rfl|rfl
    · exact Mill.support1
    · exact Mill.support2
  have su : b+b^2 ≤ 1 := by nlinarith
  constructor
  · refine ⟨by unfold fittedX; fun_prop,by unfold fittedY; fun_prop,
      measurable_const,measurable_const,fittedX_mean wt _,bp,bu,integrable_const _,?_,?_⟩
    · simp
    · filter_upwards [supp] with w hw
      obtain ⟨xw,yw⟩ := fitted_row_scale hw ax vy
      simp only [Pi.zero_apply,norm_zero,add_zero]
      exact ⟨bp.le,xw,yw,by positivity,by positivity,
        (norm_add_le _ _).trans ((add_le_add xw yw).trans su)⟩
  · filter_upwards [supp] with w hw
    obtain ⟨xw,yw⟩ := fitted_row_scale hw ax vy
    rw [neg_zero,add_zero,add_zero]
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact (add_le_add xw yw).trans su

theorem fitted_scale_half (up : ∀ i,0 < u i) (ru : r ≤ 1)
    (a3 : 128*(∑ i,u i^3) ≤ r) (i : Fin n) : u i ≤ 1/2 := by
  have h := single_le_sum (f:=fun i => u i^3) (fun j _ => pow_nonneg (up j).le _) (mem_univ i)
  by_contra! b
  have z := pow_lt_pow_left₀ b (by norm_num) (by decide : 3 ≠ 0)
  have h' : u i ^ 3 ≤ ∑ j,u j ^ 3 := h
  linarith only [h',z,ru,a3]

end HD44.Six.Counts.SparseRank.Tiles
