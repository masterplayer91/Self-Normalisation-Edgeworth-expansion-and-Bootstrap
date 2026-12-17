import HD44.LiftTrim
import HD44.WaveTransfer
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

def mass (n : ℕ) (a : Index p → ℝ) :=
  ∑ e ∈ liftIndices p 4, |a e| * cutoff n p ^ deg e
def error (n : ℕ) (a : Index p → ℝ) (x : Vec p) :=
  ∑ e ∈ liftIndices p 4, |a e| * err n e x

variable {α : Index p → ℝ}

theorem loss (x : Vec p) (n : ℕ) [NeZero n] (α : Index p → ℝ) :
    |poly α x - poly α (clip n x)| ≤ error n α x := by
  unfold poly error
  rw [←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro e he
  rw [←mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (mono_loss n x he) (abs_nonneg _)

theorem loss_int (mom : Sixth (P:Measure (Vec p)) M) (n : ℕ) (α : Index p → ℝ) :
    Integrable (error n α) (P:Measure (Vec p)) := by
  unfold error err
  exact integrable_finset_sum _ (fun e _ =>
    (((integrable_finset_sum _ (fun j _ => mom.int6 j)).const_mul _).const_mul _).const_mul _)

theorem loss_avg (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M)
    (ac : mass n α ≤ H) :
    (∫ x,error n α x ∂(P:Measure (Vec p))) ≤ H*widthScale n p*(4*M) := by
  have bp := cut_pos (n:=n) (p:=p)
  have wp : 0 ≤ widthScale n p := by unfold widthScale;positivity
  have h (e : Index p) : Integrable (fun x => |α e| * err n e x) (P:Measure (Vec p)) :=
    (((integrable_finset_sum _ (fun j _ => mom.int6 j)).const_mul _).const_mul _).const_mul _
  apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ac wp)
    (by positivity : 0 ≤ 4*M))
  unfold error
  rw [integral_finset_sum _ (fun e _ => h e)]
  unfold mass
  rw [sum_mul,sum_mul]
  apply sum_le_sum
  intro e he
  unfold err
  rw [integral_const_mul,integral_const_mul,integral_const_mul,
      integral_finset_sum _ (fun j _ => mom.int6 j)]
  have u := sum_le_sum (s:=supp e) fun j _ => mom.mom6 j
  rw [sum_const,nsmul_eq_mul] at u
  have v := u.trans (mul_le_mul_of_nonneg_right
    (show ((supp e).card:ℝ) ≤ 4 by exact_mod_cast supp_le he) mn)
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left v wp) (by positivity)) (abs_nonneg _)

theorem gap_trimmed (mom : Sixth (P:Measure (Vec p)) M) (mn : 0 ≤ M)
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (ac : mass n α ≤ H)
    (eng : 1/(n:ℝ) ≤ ∑ e ∈ liftIndices p 4,α e^2) (t : ℝ) :
    gapConstant b ρ * min 1 (t^2/n) ≤ 1 -
      ‖phi (P:Measure (Vec p)) (fun x => t * poly α (clip n x))‖^2 +
      16*M*H*|t| * widthScale n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have h : (|t| / √(n:ℝ))^2 ≤ ∑ e ∈ liftIndices p 4,(t*α e)^2 := by
    simp only [div_pow,sq_abs,sq_sqrt np.le,mul_pow,←mul_sum]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left eng (sq_nonneg t)
  have g := lift_gap gap bp (by positivity : 0 ≤ |t| / √(n:ℝ)) h
  rw [div_pow,sq_abs,sq_sqrt np.le] at g
  simp only [mul_assoc,←mul_sum] at g
  have i := transfer (P:Measure (Vec p)) (f:=fun x => t*poly α x)
    (g:=fun x => t*poly α (clip n x)) (measurable_const.mul (poly_meas α))
    (measurable_const.mul ((poly_meas α).comp clip_meas))
    ((loss_int mom n α).const_mul |t|) (fun x => by
      rw [←mul_sub,abs_mul];exact mul_le_mul_of_nonneg_left (loss x n α) (abs_nonneg _))
  rw [integral_const_mul] at i
  refine (g.trans i).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (loss_avg mom mn ac) (abs_nonneg t)]
end Osc
end HD44.Six
