import HD44.AffinePhase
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

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

def localFee (n p : ℕ) (z : ℝ) :=
  (Set.Icc (-Dsize n p) (Dsize n p)).indicator (fun _ => mu n p) z
theorem fee_nn (z : ℝ) : 0 ≤ localFee n p z :=
  Set.indicator_nonneg (fun _ _ => mu_pos.le) _
theorem fee_int : Integrable (localFee n p) :=
  ((integrableOn_const (C:=mu n p) (s:=Set.Icc (-Dsize n p) (Dsize n p))).mpr
    (.inr measure_Icc_lt_top)).integrable_indicator measurableSet_Icc

theorem fee_cost (rs : goalRate n p ≤ 1) : (∫ z,localFee n p z) ≤ 2 := by
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have e : eps n p ≤ 1 := by
    rw [←rate_eq] at rs
    exact le_of_not_gt fun f => (not_le_of_gt (one_lt_pow₀ f (by decide : (4:ℕ) ≠ 0))) rs
  have m : Dsize n p * mu n p = eps n p := by rw [←mu_sq,eps];ring
  unfold localFee
  rw [integral_indicator measurableSet_Icc,setIntegral_const,
    Real.volume_real_Icc_of_le (by linarith),smul_eq_mul]
  linarith only [e,m]

theorem damping_n (cp : 0 < c) (n : ℕ) [NeZero n] :
    exp (-c*n) ≤ (2/c^2)/(n:ℝ)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  nlinarith [quadratic_le_exp_of_nonneg (show 0 ≤ c*(n:ℝ) by positivity),
    mul_pos cp np]

theorem rate_cancel (loc : Location n p q T) :
    (goalRate n p/q)⁻¹ ≤ T*(n:ℝ)^2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := size_lb (n:=n) (p:=p)
  have tp := loc.Ap
  have u : q ≤ T*Dsize n p := by nlinarith [loc.up,one_le_mul_of_one_le_of_one_le tp d]
  have e := u.trans (mul_le_mul_of_nonneg_left
    (show Dsize n p ≤ Dsize n p ^ 6 from le_self_pow₀ d (by decide)) (zero_le_one.trans tp))
  rw [inv_div,goalRate,div_le_iff₀ (by positivity)]
  field_simp
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (n:ℝ))]

def bill (n p : ℕ) (r c U V W z : ℝ) :=
    dens0*U*exp (-c*z^2) + (V/(n:ℝ)^2)*gaussianPDFReal 0 1 (r*z) +
    dens0*W*localFee n p z
def globalCost (T c U V W : ℝ) := dens0*U*√(π/c) + V*T + dens0*W*2

theorem bill_bound (loc : Location n p q T) (cp : 0 < c)
    (U : ℝ) (vn : 0 ≤ v) (wn : 0 ≤ w) :
    Integrable (bill n p (goalRate n p/q) c U v w) ∧
    (∫ z,bill n p (goalRate n p/q) c U v w z) ≤ globalCost T c U v w := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have rp := div_pos (goal_pos (n:=n) (p:=p)) loc.sp
  have i := (integrable_exp_neg_mul_sq cp).const_mul (dens0*U)
  have j := ((integrable_gaussianPDFReal 0 1).comp_mul_left' rp.ne').const_mul (v/(n:ℝ)^2)
  have k := (fee_int (n:=n) (p:=p)).const_mul (dens0*w)
  refine ⟨(i.add j).add k,?_⟩
  unfold bill globalCost
  have add := integral_add (i.add j) k
  simp only [Pi.add_apply] at add
  rw [add,integral_add i j,integral_const_mul,integral_const_mul,
    integral_const_mul,integral_gaussian,Measure.integral_comp_mul_left,
    integral_gaussianPDFReal_eq_one 0 (by norm_num : (1:NNReal) ≠ 0),smul_eq_mul,mul_one,
    abs_inv,abs_of_pos rp]
  have m := mul_le_mul_of_nonneg_left (rate_cancel loc) (show 0 ≤ v/(n:ℝ)^2 by positivity)
  have a : v/(n:ℝ)^2*(T*(n:ℝ)^2) = v*T := by field_simp; ring
  exact add_le_add (add_le_add le_rfl (m.trans_eq a))
    (mul_le_mul_of_nonneg_left (fee_cost loc.small) (mul_nonneg dens0_pos.le wn))
end Osc
end HD44.Six
