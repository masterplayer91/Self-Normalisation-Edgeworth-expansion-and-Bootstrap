import HD44.Location
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

def kept (n : ℕ) (s : ℝ) (j : Fin p) (y : Vec p) :=
  amp n s*core (cutoff n p) (y j)
def cutX (n : ℕ) (s : ℝ) (j : Fin p) (_ : Fin n) := kept n s j
def tags (n : ℕ) (j : Fin p) (_ : Fin n) := marked (cutoff n p) j

theorem var_integrable (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    Integrable (fun y => y j^2) (P:Measure (Vec p)) := by
  simpa only [pow_two] using pair_int mom j j
theorem lin_integrable (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p) :
    Integrable (fun y => y j) (P:Measure (Vec p)) := by
  apply ((integrable_const (1:ℝ)).add (var_integrable mom j)).mono'
    (measurable_pi_apply j).aestronglyMeasurable
  filter_upwards with y
  change ‖y j‖ ≤ 1+y j^2
  rw [Real.norm_eq_abs]
  nlinarith [sq_nonneg (|y j|-1),sq_abs (y j),sq_nonneg (y j)]

theorem cap_core (bp : 0 ≤ b) (x : ℝ) : |core b x| ≤ b := by
  unfold core;split
  · simpa
  next q => exact le_of_not_gt q

variable (h : Location n p s A)
include h
theorem kept_cap (j : Fin p) (x : Vec p) : |kept n s j x| ≤ A := by
  rw [kept,abs_mul,abs_of_pos (ap h)]
  exact (mul_le_mul_of_nonneg_left (cap_core cut_pos.le _) (ap h).le).trans (amp_cap h)
theorem kept_bd (j : Fin p) : BD (kept n s j) :=
  ⟨measurable_const.mul ((core_meas _).comp (measurable_pi_apply j)),A,
   zero_le_one.trans h.Ap,kept_cap h j⟩

theorem loss_power (j : Fin p) (x : Vec p) (k : ℕ) (kp : 0 < k) (ku : k ≤ 6) :
    |kept n s j x ^k - (amp n s*x j)^k| ≤ (A^k*widthScale n p)*x j^6 := by
  have an := zero_le_one.trans h.Ap
  have bp := cut_pos (n:=n) (p:=p)
  unfold kept core;split_ifs with z
  · rw [mul_zero,zero_pow kp.ne',zero_sub,abs_neg,abs_pow,abs_mul,abs_of_pos (ap h),←cut_scale,
        ←div_eq_mul_inv,div_mul_eq_mul_div,le_div_iff₀ (pow_pos bp 6)]
    have q : 1 ≤ |x j| / cutoff n p := (one_le_div bp).mpr z.le
    have w : (amp n s* |x j|)^k ≤ A^k*(|x j|/cutoff n p)^6 := by
      refine (pow_le_pow_left₀ (by have := ap h; positivity) (show amp n s * |x j| ≤ A*(|x j|/cutoff n p) from ?_) k).trans ?_
      · rw [←mul_div_assoc,le_div_iff₀ bp];linarith only [mul_le_mul_of_nonneg_right (amp_cap h) (abs_nonneg (x j))]
      rw [mul_pow];exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ q ku) (by positivity)
    rw [div_pow,Even.pow_abs (by decide : Even 6),←mul_div_assoc,le_div_iff₀ (pow_pos bp 6)] at w
    exact w
  rw [sub_self,abs_zero]
  unfold widthScale; positivity

theorem bias_power (mom : Sixth (P:Measure (Vec p)) M) (j : Fin p)
    (kp : 0 < k) (ku : k ≤ 6) (yi : Integrable (fun y => y j ^k) (P:Measure (Vec p))) :
    n * |(∫ y,kept n s j y ^k ∂(P:Measure (Vec p))) -
      (amp n s)^k*(∫ y,y j ^k ∂(P:Measure (Vec p)))| ≤ A^k*M := by
  have an := zero_le_one.trans h.Ap
  have e := kept_bd h j
  have u : Integrable (fun y => kept n s j y ^k) (P:Measure (Vec p)) := by
    refine int_bdd _ (e.m.pow_const _) (V:=A^k) (fun x => ?_)
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (kept_cap h j x) _
  rw [←integral_const_mul,←integral_sub u (yi.const_mul _)]
  have l := (abs_integral_le_integral_abs (μ:=(P:Measure (Vec p)))
    (f:=fun y => kept n s j y ^k - amp n s ^k * y j ^k)).trans
    (integral_mono (u.sub (yi.const_mul _)).abs
      ((mom.int6 j).const_mul (A^k*widthScale n p)) (fun x => by
       simpa only [Pi.sub_apply, mul_pow] using loss_power h j x k kp ku))
  rw [integral_const_mul] at l
  apply (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg n)).trans
  have mm : 0 ≤ ∫ y,y j^6 ∂(P:Measure (Vec p)) := (integral_nonneg (μ:=(P:Measure (Vec p))) (fun y => show 0 ≤ y j^6 by positivity))
  have q := mul_le_mul h.small (mom.mom6 j) mm zero_le_one
  have w := mul_le_mul_of_nonneg_left q (pow_nonneg an k)
  rw [←cost_id (n:=n)] at w
  linarith only [w]
end Mill

end HD44.Six
