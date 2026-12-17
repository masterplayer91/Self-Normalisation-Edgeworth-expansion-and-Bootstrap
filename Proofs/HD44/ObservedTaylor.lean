import HD44.TrialTaylor
import HD44.RankEndpoint
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {ν : ProbabilityMeasure ℝ} {ω : Weights p C} {V S : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {X : Ω → Finset (Fin p)} {e : Fin p → ℝ} {φ : Sheet p}

open Correction
variable {ξ : Vec n} {j : Fin p} {U : Correction.Faces n p}

def remainderLimit (M H : ℝ) := exp (-(slack M / (1 / (4096*H+1))))^4

theorem remainder_small (mn : 0 ≤ M) (hn : 0 ≤ H)
    (r : goalRate n p < remainderLimit M H) :
    1024*H*widthGram n p M 4^2 ≤ 1/4 := by
  have u := width_small mn (by positivity : 0 < 1/(4096*H+1)) r
  have g : 0 ≤ widthGram n p M 4 := by
    have d : 0 < logInv n p := by
      apply log_pos
      apply lt_of_lt_of_le r
      unfold remainderLimit
      exact pow_le_one₀ (exp_nonneg _) (exp_le_one_iff.mpr (neg_nonpos.mpr
        (div_nonneg (by unfold slack;positivity) (by positivity))))
    have h := eps_pos (n:=n) (p:=p)
    unfold widthGram;positivity
  have m : 0 < 4096*H+1 := by positivity
  have u' := (le_div_iff₀ m).mp u
  have t := mul_le_mul_of_nonneg_left (show widthGram n p M 4 ≤ 1 by
    nlinarith only [u',mul_nonneg hn g]) (mul_nonneg hn g)
  linarith only [t,u',g]

/-- The endpoint uses the sparse inverse at the shifted level. There is
no exact Gaussian quantile in the smooth path hypotheses. -/
structure ObservedPath (P : RowLaw p) (Y : Rows n p) (q a value : ℝ)
    (U : Majorant ω j S) where
  f : ℝ → ℝ
  endpoint : f 1 = height Y j * cut n (trim Y) q (a - jetH q a Y)
  jet : cubic f = value
  smooth : ContDiffOn ℝ 4 f unitSeg
  fourth : ∀ v ∈ unitSeg, q * |iteratedDerivWithin 4 f unitSeg v| ≤ bound4 P Y U + S*goalRate n p

def observedCostAt (η K M κ S : ℝ) :=
  2*Winner.inverseCost η (locationCost η K)*fee M K (locationCost η K) κ +
    4*S*slotC M + S

theorem observed_center (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q (locationCost η K))
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K (locationCost η K) κ)
    (rl : goalRate n p < Mill.limit η M K) (cst : Constants η J 1 L δ)
    (ac : a ∈ Set.Icc η (1-η)) (ok : good P M 1 δ ω Y)
    (size : |jetH q a Y| ≤ J*√(budget n 0 ω Y))
    (rs' : goalRate n p < remainderLimit M S)
    (small : (2*Winner.inverseCost η (locationCost η K)*fee M K (locationCost η K) κ + S)
      *goalRate n p ≤ 1/4)
    (large : observedCostAt η K M κ S ≤ L^2/2)
    (paths : ∀ j : Fin p, ∃ W : Majorant ω j S, Nonempty (ObservedPath P Y q a (U j Y) W)) :
    AtCenter q 1 L (a-jetH q a Y) U Y (budget n 0 ω Y) := by
  have ch := chart_of_sample mn cst.eta law.std rl loc lo ok.1
  have reg := reg_of_limit mn cst.eta law.std rl ok.1
  have e := (width cst (budget_pos le_rfl ω Y) ok.2.2 size).1
  have dn := shift_positive cst.jp ω Y 1
  have lp := mul_nonneg cst.lp.le (budget_pos (n:=n) le_rfl ω Y).le
  have pa : padded η (a-jetH q a Y) := central_shift ac (by
    rw [sub_right_comm,sub_self,zero_sub,abs_neg]
    linarith only [e,dn,lp])
  have cl := close_trimmed (regime mn kp (lt_min_iff.mp rs).1).small ok.1 mn
    (by norm_num : (1:ℝ) ≤ 4)
  have ctrl := uniform_control mn cst.eta kp ku law loc lo rs cl
  intro j
  obtain ⟨W,⟨d⟩⟩ := paths j
  let s := a - jetH q a Y
  let c := 2*Winner.inverseCost η (locationCost η K)*fee M K (locationCost η K) κ
  let u := height Y j * cut n (trim Y) q s
  have z : q * |Correction.cutoff Y j s - u| ≤ c * goalRate n p :=
    face_endpoint ctrl (ch.small j) pa (ctrl.cut_spec pa)
  have v : q * |u - U j Y| ≤ bound4 P Y W + S*goalRate n p := by
    have r : ∀ t ∈ unitSeg, ‖iteratedDerivWithin (3+1) d.f unitSeg t‖ ≤
        (bound4 P Y W + S*goalRate n p) / q := by
      intro t ht
      rw [Real.norm_eq_abs,le_div_iff₀ loc.sp,mul_comm]
      exact d.fourth t ht
    have t := taylor_mean_remainder_bound (f:=d.f) (n:=3)
      (show (0:ℝ) ≤ 1 by norm_num) d.smooth (show (1:ℝ) ∈ unitSeg from ⟨zero_le_one,le_rfl⟩) r
    change ‖d.f 1 - cubic d.f‖ ≤ _ at t
    norm_num [Real.norm_eq_abs,Nat.factorial,d.endpoint,d.jet] at t
    rw [mul_comm,←le_div_iff₀ loc.sp]
    unfold u s
    linarith only [t,div_nonneg (add_nonneg (nn_bound P W Y) (mul_nonneg W.pos (goal_pos (n:=n) (p:=p)).le)) loc.sp.le]
  have d0 := mul_le_mul_of_nonneg_left (abs_sub_le (Correction.cutoff Y j s) u (U j Y)) loc.sp.le
  rw [mul_add] at d0
  refine (d0.trans (add_le_add z v)).trans (le_min ?_ ?_)
  · have f := (bound_small reg W).trans (remainder_small mn W.pos rs')
    change (c+S)*goalRate n p ≤ 1/4 at small
    linarith only [small,f]
  have cp : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num)
    (Winner.inv_pos cst.eta (cost_pos cst.eta K)).le) (fee_nn kp)
  have cost := (rate_le Y ω).trans (le_add_of_nonneg_right (cc_nn Y j))
  have endpay := mul_le_mul_of_nonneg_left cost cp
  have centpay := mul_le_mul_of_nonneg_left cost W.pos
  have u0 := mul_le_mul_of_nonneg_right large (goal_pos.le.trans cost)
  change (c + 4*S*slotC M + S)*_ ≤ _ at u0
  linarith only [endpay,centpay,bound_charge reg W,u0]

end SparseRank
end Counts
end HD44.Six
