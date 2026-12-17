import HD44.PopRetRare
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}

variable [NeZero n] [NeZero p] {α : Index p → ℝ} {U G : ℝ}
  {g : Vec p → ℝ} {E : Set (Vec p)}

open Uniform.Cubic (On dir_l1_general)
variable {y z θ : Vec p} {I : Finset (Fin p)}
  {F : Fin p → Cubic p} {V : ∀ j, Fin (F j).count → ℝ}

variable {s : Vec p}

open Uniform.Cubic (cutoff_log log_dim_room small_order)
open Counts.SparseRank (order)
def coeffCost (A B : ℝ) := 1+3*A^2*B^2

def cutoffRate (M A B H b ρ L J : ℝ) :=
  min (budget M (coeffCost A B) H b ρ) ((exp (-(2 + 68*L + L*J)))^4)

theorem cutoffRate_pos (mn : 0 ≤ M) (hn : 0 ≤ H) (bp : 0 < b) (ru : ρ < 1)
    (A B L J : ℝ) : 0 < cutoffRate M A B H b ρ L J := by
  apply lt_min (budget_pos mn (by unfold coeffCost;positivity) hn bp ru)
  positivity

theorem score_small (ln : 0 ≤ L) (jp : 0 < J) (io : I.card ≤ order n p)
    (rs : goalRate n p < cutoffRate M A B H b ρ L J) :
    4*L ≤ Dsize n p ∧ 2 ≤ logInv n p ∧ (I.card:ℝ) ≤ 2*logInv n p ∧
    (I.card:ℝ) ≤ Dsize n p ∧ L*eps n p ≤ 1/64 ∧ eps n p ≤ 1 ∧ L*J*eps n p^2 ≤ 1 := by
  unfold cutoffRate at rs
  have g := cutoff_log (lt_min_iff.mp rs).2
  have v := mul_nonneg ln jp.le
  have e : 2 ≤ logInv n p := by linarith
  obtain ⟨_,k,d,u⟩ := small_order e io
  have r := add_one_le_exp (logInv n p)
  rw [logInv,Real.exp_neg,Real.exp_log eps_pos] at r
  have ep := eps_pos (n:=n) (p:=p)
  have pay := mul_le_mul_of_nonneg_right r ep.le
  rw [inv_mul_cancel₀ ep.ne'] at pay
  have f := mul_le_mul_of_nonneg_right g.le ep.le
  have dx := log_dim_room (n:=n) (p:=p)
  refine ⟨by linarith,e,k,d,?_,u,?_⟩
  · unfold logInv at f
    linarith only [f,pay,ep,mul_nonneg v ep.le,mul_nonneg ln ep.le]
  · unfold logInv at f
    linarith only [f,pay,ep,mul_nonneg ln ep.le,mul_le_mul_of_nonneg_left
      (show eps n p^2 ≤ eps n p by nlinarith) v]

def retainPrice (B b ρ : ℝ) := (1+B^2)/min (gapConstant b ρ/16) (1/(64*exp 1))

theorem retainPrice_pos (bp : 0 < b) (ru : ρ < 1) (B : ℝ) :
    0 < retainPrice B b ρ := by
  have g := gap_pos bp ru
  unfold retainPrice;positivity

theorem price_eq (B b ρ : ℝ) :
    (1+B^2)/retainPrice B b ρ = min (gapConstant b ρ/16) (1/(64*exp 1)) := by
  rw [retainPrice,div_div_eq_mul_div, mul_comm (1+B^2),mul_div_cancel_right₀ _ (by positivity)]

theorem loss_upper (bp : 0 < b) : lossRate b ρ 1/8 ≤ 1 := by
  have q : gapConstant b ρ ≤ 1 := by
    rw [gapConstant,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (max ρ 0)]
  rw [lossRate,div_le_iff₀ (by norm_num),div_le_iff₀ (by positivity)]
  linarith only [q,one_le_pow₀ (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2*1)) (n:=2)]

end Osc.Retain
end HD44.Six
