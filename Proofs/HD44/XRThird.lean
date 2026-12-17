import HD44.XRQuad
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


open TrialPoly (Coord covar)
variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ} {R e : ℝ}
variable {c : ℂ} {L g : Slot p → ℂ} {Q h : Slot p → Slot p → ℂ}
variable {g₀ : Coord p → ℂ} {h₀ : Coord p → Coord p → ℂ}

namespace Row
theorem quad_third_one (g : Slot p → ℂ) (h : Slot p → Slot p → ℂ) (i j : Slot p) :
    (if SingleThird ![i,j] then ‖quadWeight g h (i,j)‖ else 0) ≤
      ((if SingleThird ![i] then ‖g i‖ else 0)*‖g j‖ +
        ‖g i‖*(if SingleThird ![j] then ‖g j‖ else 0)) +
        (if SingleThird ![i,j] then ‖h i j‖ else 0) := by
  by_cases st : SingleThird ![i,j]
  · rw [if_pos st,if_pos st]
    refine (quad_norm g h i j).trans (add_le_add ?_ le_rfl)
    rcases single_two i j st with s | s
    · rw [if_pos s]
      exact le_add_of_nonneg_right (by split_ifs <;> positivity)
    · rw [if_pos s]
      exact le_add_of_nonneg_left (by split_ifs <;> positivity)
  · rw [if_neg st,if_neg st]
    split_ifs <;> positivity

theorem quad_third (ho : 1 ≤ H) (ep : 0 ≤ e) (gm : ∑ i, ‖g i‖ ≤ H)
    (ga : (∑ i, if SingleThird ![i] then ‖g i‖ else 0) ≤ H*e)
    (ha : (∑ i, ∑ j, if SingleThird ![i,j] then ‖h i j‖ else 0) ≤ H*e) :
    (∑ s : Slot p × Slot p, if SingleThird ![s.1,s.2] then ‖quadWeight g h s‖ else 0) ≤
      4*H^2*e := by
  have hn := zero_le_one.trans ho
  rw [Fintype.sum_prod_type]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => quad_third_one g h i j).trans ?_
  simp only [sum_add_distrib,←mul_sum,←sum_mul]
  have gh : H ≤ H^2 := by nlinarith only [ho]
  have b := mul_le_mul ga gm (by positivity) (by positivity)
  linarith only [b,ha,mul_le_mul_of_nonneg_right gh ep, mul_nonneg hn ep]

theorem absorb (ho : 1 ≤ H) :
    1 + 2*H + 2*(4*H^2) ≤ exp (10*H) := by
  have hn := zero_le_one.trans ho
  have a := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (5*H)) 2
  rw [sq (exp _), ←Real.exp_add,show 5*H + 5*H = 10*H by ring] at a
  nlinarith only [a, ho]

theorem replace_bounds {u v u₀ v₀ : ℂ} (hn : 1 ≤ H) (rn : 0 ≤ R) (ep : 0 ≤ e)
    (hc : ‖c - 1‖ ≤ R*e^2)
    (lin : ‖u-u₀‖ ≤ 2*H*R*e^4 ∧ ‖u₀‖ ≤ 2*H*R*e^2)
    (quad : ‖v-v₀‖ ≤ 2*(4*H^2)*R*e^4 ∧ ‖v₀‖ ≤ 2*(4*H^2)*R*e^2) :
    ‖(c+u+v)-(c+u₀+v₀)‖ ≤ R*exp (10*H)*e^4 ∧ ‖(c+u₀+v₀)-1‖ ≤ R*exp (10*H)*e^2 := by
  have bill (d : ℕ) := mul_le_mul_of_nonneg_right (absorb hn)
    (show 0 ≤ R*e^d by positivity)
  constructor
  · rw [show (c+u+v)-(c+u₀+v₀) = (u-u₀)+(v-v₀) by ring]
    refine (norm_add_le _ _).trans ((add_le_add lin.1 quad.1).trans ?_)
    linarith only [bill 4,show 0 ≤ R*e^4 by positivity]
  · rw [show (c+u₀+v₀)-1 = (c-1)+u₀+v₀ by ring]
    refine (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add hc lin.2)) quad.2).trans ?_)
    linarith only [bill 2]
end Row

end HD44.Six.Counts.SparseRank.Pop
