import HD44.WPrePhase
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


theorem prePhase_exp (loc : Location n p q T) (ne : I.Nonempty) (jp : 1 ≤ j₀)
    (su : (scaleB n p I.card j₀ q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hv : v ∈ innerBall n I H) :
    ‖Complex.exp (prePhase I θ (scaleB n p I.card j₀ q) v) - 1‖ ≤
      prePrice L H T ^ I.card * goalRate n p := by
  let z := prePhase I θ (scaleB n p I.card j₀ q) v
  have e : ‖Complex.exp z - 1‖ ≤ ‖z‖*exp ‖z‖ := by
    have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
    norm_num [sum_range_succ,Nat.factorial] at h
    exact h
  have sn : 0 ≤ preSize L H := by unfold preSize;positivity
  have gp := goal_pos (n:=n) (p:=p)
  have sp : 0 < preScale T := by unfold preScale; positivity
  have h := phase_scale tp hv (scaleB n p I.card j₀ q)
  have b : ‖z‖ ≤ preSize L H :=
    h.trans (mul_le_of_le_one_left sn su)
  have m : ‖z‖ ≤ (preScale T ^ I.card * goalRate n p) * (1+preSize L H) :=
    h.trans (mul_le_mul (smoothing_cost loc ne.card_pos jp su)
      (le_add_of_nonneg_left zero_le_one) sn (by positivity))
  have u : 1 ≤ (1+preSize L H)*exp (preSize L H) :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right sn) (Real.one_le_exp sn)
  refine e.trans ((mul_le_mul m (exp_le_exp.mpr b) (exp_nonneg _) (by positivity)).trans ?_)
  rw [mul_assoc,prePrice,mul_pow,mul_right_comm (preScale T ^ I.card)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (le_self_pow₀ u ne.card_pos.ne') (by positivity)) gp.le

/-- Uniform removal of the Gaussian regularization on the inner ball.
The factor exp(-θ·x) is preserved for the later Gaussian integration. -/
theorem prefactor_diff (loc : Location n p q T) (ne : I.Nonempty) (jp : 1 ≤ j₀)
    (su : (scaleB n p I.card j₀ q)^2 * ((I.card:ℝ)*Dsize n p) ≤ 1)
    (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (x : Vec p) {v : I → ℝ} (hv : v ∈ innerBall n I H) :
    ‖prefactor I θ x (scaleB n p I.card j₀ q) v - prefactor I θ x 0 v‖ ≤
      prePrice L H T ^ I.card * goalRate n p * exp (-(∑ j,θ j*x j)) := by
  rw [prefactor_shift,norm_mul,prefactor_zero_norm]
  exact mul_le_mul_of_nonneg_right (prePhase_exp loc ne jp su tp hv) (exp_nonneg _)

end HD44.Six.Counts.SparseRank.Tiles
