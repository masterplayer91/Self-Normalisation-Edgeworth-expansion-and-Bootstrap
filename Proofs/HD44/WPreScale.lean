import HD44.WScale
import HD44.TrialPolyFloor
import HD44.RDensityEnergy
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}

open Uniform.Cubic (scaleB heightB)
variable {T j₀ : ℝ} {v : I → ℝ}


def preScale (T : ℝ) := (exp 1)^100 * (2*(|T|+1))
def preSize (L H : ℝ) := |L|+H^2
def prePrice (L H T : ℝ) := preScale T * ((1+preSize L H) * exp (preSize L H))

theorem prePrice_pos (L H T : ℝ) : 0 < prePrice L H T := by
  unfold prePrice preScale preSize
  positivity

theorem blur_pre_cost (loc : Location n p q T) (kp : 0 < k) :
    blurWidth n p k q ≤ preScale T ^ k * goalRate n p := by
  have qp := loc.sp
  have tp := zero_lt_one.trans_le loc.Ap
  have qi : q⁻¹ ≤ 2*(|T|+1) := by
    refine le_trans ?_ (show 2*(T+1) ≤ 2*(|T|+1) by linarith only [le_abs_self T])
    rw [inv_le_iff_one_le_mul₀ qp,mul_comm _ q]
    exact (div_le_iff₀ (by positivity : 0 < 2*(T+1))).mp (location_lower loc)
  have a : (k:ℝ)^100 ≤ ((exp 1)^100)^k := by
    rw [pow_right_comm,← Real.exp_nat_mul,mul_one]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [add_one_le_exp (k:ℝ)]) _
  have b := qi.trans (le_self_pow₀
    (show 1 ≤ 2*(|T|+1) by linarith only [abs_nonneg T]) kp.ne')
  rw [blurWidth,div_eq_mul_inv,mul_right_comm,preScale,mul_pow]
  exact mul_le_mul_of_nonneg_right (mul_le_mul a b (by positivity) (by positivity)) goal_pos.le

theorem smoothing_cost (loc : Location n p q T) (kp : 0 < k) (jp : 1 ≤ j₀)
    (su : (scaleB n p k j₀ q)^2 * ((k:ℝ)*Dsize n p) ≤ 1) :
    (scaleB n p k j₀ q)^2 * ((k:ℝ)*Dsize n p) ≤ preScale T ^ k * goalRate n p := by
  have ku : 1 ≤ (k:ℝ) := by exact_mod_cast kp
  have kd := one_le_mul_of_one_le_of_one_le ku (size_lb (n:=n) (p:=p))
  have h := one_le_mul_of_one_le_of_one_le jp kd
  have hp : 0 < heightB n p k j₀ := zero_lt_one.trans_le (Real.one_le_sqrt.mpr h)
  have hs : (k:ℝ)*Dsize n p ≤ heightB n p k j₀ ^2 := by
    rw [heightB,Real.sq_sqrt (zero_le_one.trans h)]
    exact le_mul_of_one_le_left (zero_le_one.trans kd) jp
  refine le_trans ?_ (blur_pre_cost loc kp)
  rcases le_total 1 (blurWidth n p k q) with r|r
  · exact su.trans r
  have qp := loc.sp
  have gp := goal_pos (n:=n) (p:=p)
  have bp : 0 ≤ blurWidth n p k q := by unfold blurWidth; positivity
  refine (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans ?_
  rw [←mul_pow,scaleB,div_mul_cancel₀ _ hp.ne']
  exact pow_le_of_le_one bp r (by decide)

end HD44.Six.Counts.SparseRank.Tiles
