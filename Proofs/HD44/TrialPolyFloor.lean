import HD44.TrialPolySmooth
import HD44.KernelTarget
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

def levelFloor (T : ℝ) := 1/(2*(T+1))
def maxLabels (T : ℝ) := 2*T*exp 2
def shiftLimit (T H : ℝ) := levelFloor T^2/(4*(H+1)*(1+maxLabels T))

theorem level_pos (tu : 1 ≤ T) : 0 < levelFloor T := by
  unfold levelFloor
  have tp := zero_lt_one.trans_le tu
  positivity

theorem shift_pos (tu : 1 ≤ T) (hn : 0 ≤ H) : 0 < shiftLimit T H := by
  have t := zero_lt_one.trans_le tu
  have l := level_pos tu
  unfold shiftLimit maxLabels
  positivity

theorem location_lower (loc : Location n p q T) : levelFloor T ≤ q := by
  have qr := loc.sp
  have tp := zero_lt_one.trans_le loc.Ap
  apply (div_le_iff₀ (by positivity : 0 < 2*(T+1))).mpr
  have pp : (1:ℝ) ≤ p := by exact_mod_cast NeZero.pos p
  have z : exp (-(q^2)/2) ≤ T*q := by
    have z := loc.price
    rw [←mul_div_assoc] at z
    exact (le_mul_of_one_le_left (exp_pos _).le pp).trans ((div_le_iff₀ qr).mp z)
  have l := Real.add_one_le_exp (-(q^2)/2)
  rcases le_total q 1 with r|r
  · nlinarith
  · nlinarith

theorem labels_small (loc : Location n p q T) (h : q ≤ 2) :
    (p:ℝ) ≤ maxLabels T := by
  have qp := loc.sp
  have u := loc.price
  rw [←mul_div_assoc] at u
  have z := (div_le_iff₀ qp).mp u
  have g : exp (-2) ≤ exp (-(q^2)/2) := exp_le_exp.mpr (by nlinarith)
  have d : p*exp (-2) ≤ 2*T := by
    have tp := zero_lt_one.trans_le loc.Ap
    nlinarith [mul_le_mul_of_nonneg_left g (Nat.cast_nonneg p)]
  rw [exp_neg,←div_eq_mul_inv] at d
  exact (div_le_iff₀ (exp_pos _)).mp d

theorem column_to_budget (dom : dominates ω) (Y : Rows n p) (j : Fin p) :
    columnCost Y j ≤ p * budget n 0 ω Y := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  rw [←div_le_iff₀' pp,div_eq_inv_mul,price_id]
  refine (mul_le_mul_of_nonneg_right (dom j) (cc_nn _ _)).trans ?_
  exact (single_le_sum (f:=fun k => ω.w k*columnCost Y k)
    (fun k _ => mul_nonneg (ω.nn _) (cc_nn Y k)) (mem_univ j)).trans
      (le_add_of_nonneg_left goal_pos.le)

theorem shift_small (loc : Location n p q T) (hn : 0 ≤ H) (dom : dominates ω)
    (ok : good P M 1 δ ω Y) (ds : δ ≤ shiftLimit T H) (j : Fin p) :
    columnShift Y q H (budget n 0 ω Y) j ≤ q/4 := by
  have qp := loc.sp
  rw [columnShift,div_le_iff₀ qp]
  rcases le_total 2 q with z|z
  · exact (min_le_left ..).trans (by nlinarith)
  refine (min_le_right ..).trans ?_
  let V := budget n 0 ω Y
  have vp : 0 < V := budget_pos le_rfl ω Y
  have tp := zero_lt_one.trans_le loc.Ap
  have u : columnCost Y j ≤ maxLabels T * V :=
    (column_to_budget dom Y j).trans (mul_le_mul_of_nonneg_right (labels_small loc z) vp.le)
  have mp : 0 ≤ maxLabels T := by unfold maxLabels;positivity
  have b := (le_div_iff₀ (by positivity : 0 < 4*(H+1)*(1+maxLabels T))).mp
    (show V ≤ levelFloor T^2/(4*(H+1)*(1+maxLabels T)) from ok.2.2.le.trans ds)
  have b' := pow_le_pow_left₀ (level_pos loc.Ap).le (location_lower loc) 2
  change H*(V+columnCost Y j) ≤ _
  linarith only [b,b',mul_le_mul_of_nonneg_left u hn, vp, mul_nonneg mp vp.le]

end HD44.Six.Counts.SparseRank.TrialPoly
