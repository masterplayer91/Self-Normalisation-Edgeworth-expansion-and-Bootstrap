import HD44.XTailInterface
import HD44.WYTail
import HD44.WPre
import HD44.WCoreMass
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ComplexConjugate
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Uniform.Cubic (selectSigns select_abs On extendI gau len scaleB orthant blur_lower)
open Osc.Cubic.Observed (polynomials)
open TrialPoly (innerBall ball_meas)
open Tiles (spatialScale frequencyBill ballLoss)

set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {C M L G K H B A κ σ R T b ρ J q a c : ℝ}
variable {I : Finset (Fin p)} {x : I → ℝ} {f : Fin p → Osc.Cubic p} {Y : Faces n p}
variable {z : Vec p} {D : Set (Rows n p)}

variable {η : ℝ} {t : Vec p} {F : Mat p}

open Winner (dot freq)
open Tilt.Jet (Controlled massFactor massFactor_nn)
open TrialPoly (levelFloor level_pos location_lower)
variable {y s : Vec p} {h : ℝ}

open Osc.Retain
open Uniform.Cubic (signDir prefactor outside outside_meas)
variable {U E N r W Z : ℝ} {u : I → Bool} {v : I → ℝ}


/-- The smoothing multiplier can be removed without losing the Gaussian
weight, using the unsmoothed paired comparison itself. -/
def localPrice (G L H T : ℝ) := exp G + Tiles.prePrice L H T * (1+exp G+exp G)

theorem localPrice_pos (G L H T : ℝ) : 0 < localPrice G L H T := by
  have h := Tiles.prePrice_pos L H T
  unfold localPrice
  positivity

theorem power_sum_le (an : 0 ≤ A) (bn : 0 ≤ B) (hk : 0 < k) :
    A^k + B^k ≤ (A+B)^k := by
  cases k with
  | zero => omega
  | succ k =>
    rw [pow_succ,pow_succ,pow_succ,mul_add]
    exact add_le_add
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ an (le_add_of_nonneg_right bn) _) an)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ bn (le_add_of_nonneg_left an) _) bn)

theorem wave_norm (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (u : I → Bool) (x v : I → ℝ) :
    ‖gaussianWave P I κ u x v‖ ≤
      gaussEnvelope P I κ u x * exp (-(κ/4)*len I v^2) := by
  rw [gaussianWave,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg (exp_nonneg _),abs_of_nonneg (show 0 ≤ gaussEnvelope P I κ u x from exp_nonneg _)]
  exact mul_le_mul_of_nonneg_left (base_freq_major kp law u v) (exp_nonneg _)

theorem ref_local (ne : I.Nonempty)
    (bd : ‖probeScalar n P F q a I κ u (x,v)‖ ≤ exp (G*I.card)) :
    ‖RefWave n P F q a I κ u x v‖ ≤
      ‖gaussianWave P I κ u x v‖ * (1+exp G)^I.card := by
  rw [mul_comm G,exp_nat_mul] at bd
  refine (norm_add_le ..).trans ?_
  rw [popWave,norm_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left bd (norm_nonneg _))).trans ?_
  conv_lhs => lhs; rw [←mul_one ‖_‖,←one_pow I.card]
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (power_sum_le zero_le_one (exp_pos _).le ne.card_pos)
    (norm_nonneg _)

theorem smooth_local {d : ℂ} (ne : I.Nonempty) (rs : goalRate n p ≤ 1)
    (pc : PairedControl P n F q a U κ G I u x v)
    (bd : ‖probeScalar n P F q a I κ u (x,v)‖ ≤ exp (G*I.card))
    (ds : ‖d-1‖ ≤ Tiles.prePrice L H T ^ I.card * goalRate n p) :
    ‖d * pairedWave P n q a U I κ u x v - RefWave n P F q a I κ u x v‖ ≤
      ‖gaussianWave P I κ u x v‖ * localPrice G L H T ^ I.card * goalRate n p := by
  let W := pairedWave P n q a U I κ u x v
  let V := RefWave n P F q a I κ u x v
  let b := ‖gaussianWave P I κ u x v‖
  have bn : 0 ≤ b := norm_nonneg _
  have gn := goal_pos (n:=n) (p:=p)
  have pp := Tiles.prePrice_pos L H T
  unfold PairedControl at pc
  rw [mul_comm G,exp_nat_mul] at pc
  have h : ‖W‖ ≤ b * (1+exp G+exp G)^I.card := by
    calc
      ‖W‖ = ‖V+(W-V)‖ := by rw [add_sub_cancel]
      _ ≤ ‖V‖ + ‖W-V‖ := norm_add_le ..
      _ ≤ b * (1+exp G)^I.card + b * (exp G)^I.card :=
        add_le_add (ref_local ne bd) (pc.trans (mul_le_of_le_one_right (by positivity) rs))
      _ ≤ _ := by
        rw [←mul_add]
        exact mul_le_mul_of_nonneg_left
          (power_sum_le (by positivity) (exp_pos _).le ne.card_pos) bn
  change ‖d*W-V‖ ≤ b * _ * _
  rw [show d*W-V = (W-V)+(d-1)*W by ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  refine (add_le_add pc (mul_le_mul ds h (norm_nonneg _) (by positivity))).trans ?_
  have cost := power_sum_le (exp_pos G).le
    (show 0 ≤ Tiles.prePrice L H T * (1+exp G+exp G) by positivity) ne.card_pos
  rw [mul_pow] at cost
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left cost bn) gn.le)
  unfold b
  exact le_of_eq (by ring)

end HD44.Six.Counts.SparseRank.Pop
