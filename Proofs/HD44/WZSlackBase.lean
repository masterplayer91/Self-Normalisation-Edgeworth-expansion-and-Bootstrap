import HD44.WYDecay
import HD44.WYTailDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor selectSigns)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]

variable {D g : ℝ} {W : Weights p D} {v : I → ℝ}
variable {P : RowLaw p} {j : ι → Coord p}

open Winner (freq)
open Osc.Cubic.Observed (piece blockEvent piece_meas threshold)
variable {h : ℝ}

namespace Slack

def gramBound (Y : Rows n p) :=
  1 + (∑ i, ∑ j, |gram (trim Y) i j|) / n

theorem gramBound_pos (Y : Rows n p) : 0 < gramBound Y := by
  unfold gramBound
  positivity

theorem upper (Y : Rows n p) (θ : Vec p) :
    MarkLF.quadratic Y θ ≤ gramBound Y * (∑ i, θ i^2) := by
  let V := ∑ i, θ i^2
  have vn : 0 ≤ V := by unfold V; positivity
  have bd (i) : |θ i| ≤ √V :=
    Real.le_sqrt_of_sq_le (by
      rw [sq_abs]
      exact single_le_sum (f:=fun j => θ j^2) (fun _ _ => sq_nonneg _) (mem_univ i))
  have h (i j : Fin p) : θ i * gram (trim Y) i j * θ j ≤ |gram (trim Y) i j| * V := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,mul_comm (|θ i|),mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul (bd i) (bd j) (abs_nonneg _) (sqrt_nonneg _)).trans_eq
        (by rw [←sq,sq_sqrt vn])) (abs_nonneg _)
  unfold gramBound MarkLF.quadratic
  rw [add_mul,one_mul]
  refine le_add_of_nonneg_of_le vn ?_
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  simp only [sum_mul]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

theorem spatial {x : I → ℝ} (ss : ∀ j, |s j| = 1)
    (ht : On θ I) (th : Through Y I s θ (extendI I x)) :
    (gramBound Y)⁻¹ * len I x ^ 2 ≤ ∑ i, θ i * extendI I x i := by
  let a := (gramBound Y)⁻¹
  let d := a • extendI I x
  have hd : On d I := by
    intro i hi
    simp [d,extendI,hi]
  have hsq : (∑ i, extendI I x i ^ 2) = len I x ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  have md : ∑ i,d i * extendI I x i = a * len I x ^ 2 := by
    simp only [d,Pi.smul_apply,smul_eq_mul,mul_assoc,←sq,←mul_sum,hsq]
  have de : ∑ i,d i ^ 2 = a^2 * len I x ^ 2 := by
    simp only [d,Pi.smul_apply,smul_eq_mul,mul_pow,←mul_sum,hsq]
  have b := upper Y (signDir s d)
  rw [Uniform.Cubic.sign_norm ss,de,←mul_assoc,show gramBound Y * a^2 = a by
    rw [sq,←mul_assoc]; unfold a; rw [mul_inv_cancel₀ (gramBound_pos Y).ne',one_mul]] at b
  have h : 0 ≤ MarkLF.quadratic Y (signDir s (d - θ)) := by
    rw [←MarkLF.freq_quad]
    positivity
  rw [BaseSum.quadratic_diff,BaseSum.paired hd th,md,energy_at ht th] at h
  change a * len I x ^ 2 ≤ _
  linarith only [h,b]
end Slack

end HD44.Six.Counts.SparseRank.Tiles
