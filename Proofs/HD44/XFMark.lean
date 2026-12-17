import HD44.XFTensor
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

theorem mark_bound (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (bp : 0 < b) (ru : ρ < 1)
    (norm : ∀ j, (F j).Normalized n P A)
    (lg : 2 ≤ logInv n p) (ko : I.card ≤ order n p)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit (4*L)) (up : 3 ≤ U)
    (ss : ∀ j, |s j| = 1)
    (small : price M K L ≤ Dsize n p)
    (sm : 16*M*goalRate n p ≤ gapConstant b ρ/2)
    (h : 1 ≤ H) (hd : H^2 ≤ Dsize n p)
    (bill : E+18*price M K L ≤ gapConstant b ρ/8*H^2)
    (ne : I.Nonempty) (lo : v ∉ TrialPoly.innerBall n I H) (hi : len I v ≤ n)
    {ι : Type} [Fintype ι] (r : ι → Slot p)
    (count : (Fintype.card ι:ℝ) ≤ 3*(U+2)*((I.card:ℝ)*Dsize n p)) :
    ‖marked P n θ (signDir s (extendI I v)) r‖ ≤
      exp (-E*((I.card:ℝ)*Dsize n p))/reserve U^Fintype.card ι := by
  let m := (I.card:ℝ)*Dsize n p
  have dx := size_lb (n:=n) (p:=p)
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have mp : 1 ≤ m := one_le_mul_of_one_le_of_one_le kp dx
  have vp : H*√(I.card:ℝ)*√(Dsize n p) ≤ len I v := le_of_not_ge lo
  have vl := (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h (Real.one_le_sqrt.mpr kp)) (Real.one_le_sqrt.mpr dx)).trans vp
  obtain ⟨_,_,kd,ep⟩ := small_order lg ko
  have deficit := basic_gap law mn bp ru norm ss kd vl hi sm
  have small' := small_ratio (price_pos mn).le kd small ep
  have vm : H^2*m/n ≤ min 1 ((len I v)^2/n) := by
    refine le_min (small_ratio (sq_nonneg _) kd hd ep) (div_le_div_of_nonneg_right ?_
      (Nat.cast_nonneg _))
    have a := pow_le_pow_left₀ (zero_le_one.trans
      (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h (one_le_sqrt.mpr kp))
        (one_le_sqrt.mpr dx))) vp 2
    rw [mul_pow,mul_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (zero_le_one.trans dx),mul_assoc] at a
    exact a
  rw [←card_univ]
  refine MarkLF.extract (wave_bd P n θ _) (fun i => cast_bdd (centered_bd P n (r i)))
    (reserve_pos up) univ ?_
  intro a cb
  rw [tensor, norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (one_wave law mn lg ko ht tp ln rs up r a count
    cb small' deficit) n).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  have np : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have x := mul_le_mul_of_nonneg_left ((div_le_iff₀' np).mp vm)
    (gap_pos bp ru).le
  have y := mul_le_mul_of_nonneg_right bill (zero_le_one.trans mp)
  rw [mul_sub,mul_left_comm (n:ℝ) (9:ℝ),mul_left_comm (n:ℝ) (2:ℝ),mul_div_cancel₀ _ np.ne']
  unfold m at x y
  linarith only [x,y]
end Annulus
end HD44.Six.Counts.SparseRank.Pop
