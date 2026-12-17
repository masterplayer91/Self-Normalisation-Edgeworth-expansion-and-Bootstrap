import HD44.XFCompare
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

theorem l1_freq (hn : 0 ≤ H)
    (hv : len I v ≤ H*√(I.card:ℝ)*√(Dsize n p)) :
    (∑ j,|extendI I v j|) ≤ H*I.card*√(Dsize n p) := by
  have h : On (extendI I v) I := by intro j hj; simp [extendI,hj]
  have xp : 0 ≤ len I v := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  refine (dir_l1_general h).trans ?_
  rw [←show len I v ^ 2 = ∑ j,extendI I v j^2 from Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ xp hv 2) (Nat.cast_nonneg _)).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  ring

theorem mass_core {ι : Type} [Fintype ι] (y : Fin p → ι → ℝ)
    (cn : 0 ≤ C) (hn : 0 ≤ H) (ln : 0 ≤ L)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hv : len I v ≤ H*√(I.card:ℝ)*√(Dsize n p))
    (ca : ∀ j, ∑ i, |y j i| ≤ C) :
    (∑ i,‖MarkLF.faceCoef n y θ (extendI I v) 1 i‖) ≤ C*(L+1+H)*I.card := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have xp := Real.sqrt_pos.mpr dx
  let x := √(Dsize n p)
  have bound (i) : ‖MarkLF.faceCoef n y θ (extendI I v) 1 i‖ ≤
      |contract y θ 1 x i| + |contract y (extendI I v) 1 x i| := by
    unfold MarkLF.faceCoef Uniform.Cubic.pair
    refine (norm_add_le ..).trans_eq ?_
    simp [x]
  refine (sum_le_sum (fun i _ => bound i)).trans ?_
  rw [sum_add_distrib]
  apply le_of_mul_le_mul_right _ xp
  rw [add_mul]
  have ta := (contract_le ca zero_le_one xp θ).trans
    (mul_le_mul_of_nonneg_left (l1_tilt ht tp ln) (by positivity))
  have da := (contract_le ca zero_le_one xp (extendI I v)).trans
    (mul_le_mul_of_nonneg_left (l1_freq hn hv) (by positivity))
  exact (add_le_add ta da).trans_eq (by ring)

theorem mass_outer (cn : 1 ≤ C) (cp : 0 < c) (ln : 0 ≤ L)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p))
    (hv : v ∈ (Uniform.Cubic.outside n I c)ᶜ)
    (ca : ∀ j, ∑ i, |jets n (movingFace P n q a j) i| ≤ C)
    (dp : 0 < δ) (cs : c ≤ δ/(2*C))
    (dl : 2*C*(L+1)/δ ≤ Dsize n p) :
    (∑ i,‖faceCoef P n q a θ (extendI I v) i‖) ≤ δ*((I.card:ℝ)*Dsize n p) := by
  have cx := zero_lt_one.trans_le cn
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have h : len I v ≤ (c*Dsize n p)*√(I.card:ℝ)*√(Dsize n p) := by
    refine (le_of_not_ge (show ¬len I v ≥ c*√(I.card:ℝ)*(√(Dsize n p))^3 from hv)).trans_eq ?_
    rw [pow_succ,Real.sq_sqrt dx.le]
    ring
  refine (mass_core _ cx.le (mul_pos cp dx).le ln ht tp h ca).trans ?_
  rw [mul_left_comm δ, mul_comm (I.card:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  linarith only [(div_le_iff₀ dp).mp dl,
    mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp cs) dx.le]

theorem freq_cap (cn : c ≤ 1) (kd : (I.card:ℝ) ≤ Dsize n p)
    (hv : v ∈ (Uniform.Cubic.outside n I c)ᶜ) (rt : goalRate n p ≤ 1) : len I v ≤ n := by
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  refine (le_of_not_ge (show ¬len I v ≥ c*√(I.card:ℝ)*(√(Dsize n p))^3 from hv)).trans (le_trans ?_ (n_scales rt))
  have h := (mul_le_of_le_one_left (Real.sqrt_nonneg (I.card:ℝ)) cn).trans (sqrt_le_sqrt kd)
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [show √(Dsize n p)*(√(Dsize n p))^3 = ((√(Dsize n p))^2)^2 by ring,
    Real.sq_sqrt dx.le]

theorem sign_tilt (ss : ∀ j, |s j| = 1)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) :
    On (signDir s θ) I ∧ ∑ j,(signDir s θ j)^2 ≤ L*((I.card:ℝ)*Dsize n p) := by
  constructor
  · intro j hj; simp [signDir,ht j hj]
  simpa only [signDir,mul_pow,show ∀ j, s j^2=1 from fun j => by
    rw [←sq_abs,ss,one_pow],mul_one] using tp

end Annulus
end HD44.Six.Counts.SparseRank.Pop
