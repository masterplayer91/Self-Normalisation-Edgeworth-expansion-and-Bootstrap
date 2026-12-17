import HD44.XFChart
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}
variable {w : Tuple p → ℂ} {J δ m : ℝ} {D : Set (Rows n p)}
open Uniform.Cubic (contract contract_le l1_tilt dir_l1_general inside)

variable {x : ℂ} {S Y : ℝ} {l : ℕ}
def scale (U : ℝ) := 64*(U+2)
def radius (E : ℝ) := 8*(E+4)

theorem partial_cost (up : 3 ≤ U) (mp : 1 ≤ m) (sn : 0 ≤ S)
    (dn : 0 ≤ δ) (ds : δ * (scale U^3 * 6) ≤ 1)
    (h : ‖x‖ ≤ δ*m*(1+S)^3) (yl : m/4*S ≤ Y)
    (cl : (l:ℝ) ≤ (U+2)*m) :
    ‖MarkLF.expPartial l x‖ ≤ exp (2*m+Y/16) := by
  have un : 0 < U+2 := by linarith
  have q : 0 < scale U := mul_pos (by norm_num) un
  let z := (1+S)/scale U
  have zn : 0 ≤ z := div_nonneg (by positivity) q.le
  have zs : z^3 ≤ 6*exp z := by
    have a := Real.pow_div_factorial_le_exp z zn 3
    norm_num [Nat.factorial] at a
    linarith
  have mn := zero_le_one.trans mp
  have eq : (1+S)^3 = scale U^3*z^3 := by
    rw [←mul_pow,mul_div_cancel₀ _ q.ne']
  have xb : ‖x‖ ≤ m*exp z := by
    refine h.trans ?_
    rw [eq]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left zs (by positivity))
      (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right ds (mul_nonneg mn (exp_nonneg z))]
  refine (MarkLF.partial_bound mn zn xb).trans (exp_le_exp.mpr ?_)
  refine (add_le_add (mul_le_mul_of_nonneg_left cl zn) le_rfl).trans ?_
  rw [show z*((U+2)*m) = (1+S)*m/64 by
    unfold z scale; rw [div_mul_eq_mul_div]; apply (div_eq_div_iff (by positivity)
      (by norm_num)).mpr;ring]
  linarith only [yl,mp]

theorem scalar_cost (up : 3 ≤ U) (en : 0 ≤ E) (mp : 1 ≤ m) (sn : 0 ≤ S)
    (dn : 0 ≤ δ) (ds : δ * (scale U^3 * 6) ≤ 1)
    (dr : δ * (1+4*radius E)^3 ≤ exp (-(E+2)))
    (h : ‖x‖ ≤ δ*m*(1+S)^3) (yl : m/4*S ≤ Y) (yt : 2*t ≤ Y)
    (nl : m ≤ l) (cl : (l:ℝ) ≤ (U+2)*m)
    (r : Prop) [Decidable r] (xr : r → x.re ≤ m) :
    exp t*‖(if r then Complex.exp x else 0) - MarkLF.expPartial l x‖ ≤
      exp (-E*m)*exp Y + (if r then 0 else exp (radius E*m)) := by
  have mn := zero_le_one.trans mp
  have yn : 0 ≤ Y := (show 0 ≤ m/4*S by positivity).trans yl
  have pr := partial_cost up mp sn dn ds h yl cl
  rw [←exp_add]
  rcases le_total Y (radius E*m) with y|y
  · by_cases rr : r
    · rw [if_pos rr,if_pos rr,add_zero]
      have sl : S ≤ 4*radius E :=
        le_of_mul_le_mul_left (by linarith only [yl,y] : m*S ≤ m*(4*radius E))
          (zero_lt_one.trans_le mp)
      have sb : ‖x‖ ≤ exp (-(E+2))*m := by
        refine h.trans ?_
        rw [mul_right_comm]
        exact mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl sl) 3)
            dn).trans dr) mn
      refine (mul_le_mul_of_nonneg_left (MarkLF.exp_remainder en nl mp sb) (exp_nonneg t)).trans ?_
      rw [←exp_add,exp_le_exp]
      linarith only [yt,yn]
    · rw [if_neg rr,if_neg rr,zero_sub,norm_neg]
      refine le_add_of_nonneg_of_le (exp_nonneg _)
        ((mul_le_mul_of_nonneg_left pr (exp_nonneg t)).trans ?_)
      rw [←exp_add,exp_le_exp]
      unfold radius at *
      linarith only [yt,y,mul_nonneg en mn,mp]
  have b : ‖if r then Complex.exp x else (0:ℂ)‖ ≤ exp (2*m+Y/16) := by
    split_ifs with hr
    · rw [Complex.norm_exp,exp_le_exp]
      linarith only [xr hr,mp,yn]
    simp [exp_nonneg]
  refine le_add_of_le_of_nonneg ?_ (by split_ifs <;> positivity)
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le ..).trans (add_le_add b pr))
    (exp_nonneg t)).trans ?_
  rw [←two_mul,mul_left_comm,←exp_add]
  refine le_trans ?_ (show exp 1 * exp (t+(2*m+Y/16)) ≤ _ from ?_)
  · exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_nonneg _)
  rw [←exp_add,exp_le_exp]
  unfold radius at y
  linarith only [yt,y,mp,mul_nonneg en mn]

end Annulus
end HD44.Six.Counts.SparseRank.Pop
