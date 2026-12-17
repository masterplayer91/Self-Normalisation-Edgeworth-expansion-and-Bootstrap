import HD44.XFSlot
import HD44.XFJensen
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

variable [Fintype ι]
def reserve (U : ℝ) := 1/(100*(U+2))
theorem reserve_pos (up : 3 ≤ U) : 0 < reserve U := by
  have : 0 ≤ U := by linarith
  unfold reserve
  positivity

def price (M K L : ℝ) := 4*(1+4*M) + tiltPrice M K (4*L)
theorem price_pos (mn : 0 ≤ M) : 0 < price M K L := by
  unfold price
  linarith only [mn,tiltPrice_nn M K (4*L)]

theorem light_many (law : Laws P M κ K b ρ) (mn : 0 ≤ M)
    (lg : 2 ≤ logInv n p) (ko : I.card ≤ order n p)
    (ht : On θ I) (tp : ∑ j, θ j^2 ≤ L*((I.card:ℝ)*Dsize n p)) (ln : 0 ≤ L)
    (rs : goalRate n p < tiltLimit (4*L))
    (up : 3 ≤ U) (r : ι → Slot p) (a : ι → ℝ)
    (count : (Fintype.card ι:ℝ) ≤ 3*(U+2)*((I.card:ℝ)*Dsize n p))
    (cb : ∀ i, |a i| ≤ reserve U)
    (small : price M K L*((I.card:ℝ)*Dsize n p)/n ≤ 1) :
    Light (P:Measure (Vec p))
      (fun x => score n θ x + ∑ i, a i * centeredSlot P n (r i) x)
      (2*(price M K L*((I.card:ℝ)*Dsize n p)/n)) := by
  intro t t2
  have dx := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have pp : 0 < price M K L := price_pos mn
  let m := (I.card:ℝ)*Dsize n p
  have mp : 0 ≤ m := by unfold m; positivity
  have pn : 0 ≤ price M K L*m/n := by positivity
  have e : exp (price M K L*m/n) ≤ 1+2*(price M K L*m/n) := by
    refine (exp_small ((abs_of_nonneg pn).trans_le small)).trans ?_
    nlinarith only [pn,show price M K L*m/n ≤ 1 from small]
  refine avg_pair (score_bdd n θ)
    (BD.sum univ (fun i => (BD.const (a i)).mul (bd_slot P n (r i)))) ?_ ?_
  · have ht' : On (fun j => t * θ j) I := by
      intro j hj
      simp only [ht j hj,mul_zero]
    have tp' : ∑ j, (t*θ j)^2 ≤ (4*L)*((I.card:ℝ)*Dsize n p) := by
      simp only [mul_pow,←mul_sum,show t^2=4 by rw [←sq_abs,t2];norm_num]
      linarith only [tp]
    refine le_trans ?_ e
    have h := (tilt_one_row law ht' ko tp' (by positivity) rs).1
    have eq (x : Vec p) : 2*t*score n θ x = 2*score n (fun j => t*θ j) x := by
      unfold Retain.score
      simp only [mul_assoc,←mul_sum]
      ring
    simp_rw [eq]
    refine h.trans (exp_le_exp.mpr ?_)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) mp
  · refine le_trans ?_ e
    simp_rw [mul_sum]
    refine avg_many (y:=fun i x => 2*t*(a i*centeredSlot P n (r i) x))
      (fun i => (BD.const _).mul ((BD.const _).mul (bd_slot P n (r i))))
      (one_le_exp_iff.mpr pn) ?_
    intro i
    have h : |(Fintype.card ι:ℝ)*(2*t*a i)| ≤ m/4 := by
      rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _), abs_mul,abs_mul,t2,
        abs_of_nonneg (by norm_num: (0:ℝ) ≤ 2)]
      refine (mul_le_mul count (mul_le_mul_of_nonneg_left (cb i) (by norm_num))
        (by positivity) ((Nat.cast_nonneg _).trans count)).trans ?_
      change 3*(U+2)*m * (2*2*reserve U) ≤ m/4
      unfold reserve
      have u : 0 < U+2 := by linarith
      field_simp
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_nonneg u.le mp]
    have y := slot_exp law mn lg ko h (r i)
    simp only [←mul_assoc] at y ⊢
    refine y.trans (exp_le_exp.mpr ?_)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    rw [mul_assoc (4*(1+4*M))]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (tiltPrice_nn ..)) mp

end Annulus
end HD44.Six.Counts.SparseRank.Pop
