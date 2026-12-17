import HD44.XFMark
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

theorem reserve_le (up : 3 ≤ U) : reserve U ≤ 1 := by
  unfold reserve
  exact one_div_le_one_div_of_le (by norm_num) (by linarith) |>.trans_eq (one_div_one)

variable {w : Tuple p → ℂ}
theorem poly_bound (up : 3 ≤ U) (l : ℕ) (bp : 0 ≤ B)
    (h : ∀ r : Fin l → Tuple p, ‖marked P n θ d (place r)‖ ≤
      B/reserve U^Fintype.card (MarkLF.wordSlots arity r)) :
    ‖polyPower P n θ d w l‖ ≤ B*((∑ i, ‖w i‖)/reserve U^3)^l := by
  refine (norm_sum_le ..).trans ?_
  have rp := reserve_pos up
  have r1 := reserve_le up
  have f (r : Fin l → Tuple p) :
      ‖(∏ i,w (r i))*marked P n θ d (place r)‖ ≤
        (∏ i,‖w (r i)‖)*(B/reserve U^(3*l)) := by
    rw [norm_mul,norm_prod]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (h r).trans (div_le_div_of_nonneg_left bp (by positivity)
      (pow_le_pow_of_le_one rp.le r1 (MarkLF.word_size arity_le r)))
  refine (sum_le_sum fun r _ => f r).trans_eq ?_
  rw [←sum_mul,←Fintype.prod_sum (fun (_ : Fin l) i => ‖w i‖),prod_const,
    card_univ,Fintype.card_fin,div_pow,pow_mul]
  ring

theorem finite_bound (up : 3 ≤ U) (ne : I.Nonempty)
    (a : ∑ i,‖w i‖ ≤ I.card * Dsize n p)
    (h : ∀ {ι : Type} [Fintype ι] (r : ι → Slot p),
      (Fintype.card ι:ℝ) ≤ 3*(U+2)*((I.card:ℝ)*Dsize n p) →
      ‖marked P n θ d r‖ ≤ exp (-(E+1/reserve U^3)*((I.card:ℝ)*Dsize n p))/
        reserve U^Fintype.card ι) :
    ‖finiteWave P n θ d w (MarkLF.cutoff U I n)‖ ≤ exp (-E*((I.card:ℝ)*Dsize n p)) := by
  let m := (I.card:ℝ)*Dsize n p
  let b := exp (-(E+1/reserve U^3)*m)
  have rp := reserve_pos up
  have bp : 0 ≤ b := exp_nonneg _
  have li := (MarkLF.cutoff_sizes (n:=n) up ne).2
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (show b*exp ((∑ i,‖w i‖)/reserve U^3) ≤ exp (-E*m) from ?_)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
      (by positivity) (MarkLF.cutoff U I n)) bp)
    rw [mul_sum]
    apply sum_le_sum
    intro l hl
    rw [norm_div,Complex.norm_natCast,←mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine poly_bound up l bp (fun r => h (place r) ?_)
    refine le_trans ?_ li
    exact_mod_cast (MarkLF.word_size arity_le r).trans
      (Nat.mul_le_mul_left _ (mem_range.mp hl).le)
  · unfold b
    rw [←exp_add, exp_le_exp]
    have x : (∑ i,‖w i‖)/reserve U^3 ≤ m/reserve U^3 :=
      div_le_div_of_nonneg_right a (by positivity)
    exact (add_le_add le_rfl x).trans_eq (by ring)

end Annulus
end HD44.Six.Counts.SparseRank.Pop
