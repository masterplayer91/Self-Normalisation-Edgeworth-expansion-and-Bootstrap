import HD44.PairLaw
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace GaussianPair
variable {x : Rows n p} {j k' : Fin p}

def band (s : ℝ) := Set.Ioc s (2*s)
def mass (s : ℝ) := N.real (band s)
def wide (s δ : ℝ) := Set.Ioc (s-8*δ/s) (2*s+8*δ/s)

theorem fourth_normal (sp : 0 < s) : N.real (Set.Ioi (s/2))*s^4 ≤ 256 := by
  have e : (∫ z,exp (s/2*z) ∂N) = exp (s^2/8) := by
    convert mgf_gaussianReal (X:=id) (p:=N) (μ:=0) (v:=1) Measure.map_id (s/2) using 2
    norm_num;ring
  have i : Integrable (fun z => exp (s/2*z)) N := by
    by_contra h
    exact (exp_pos _).ne' (e.symm.trans (integral_undef h))
  have q := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => exp_nonneg (s/2*z))
    i (exp (s^2/4))
  rw [e] at q
  have h : N.real (Set.Ioi (s/2)) ≤ N.real {x|exp (s^2/4) ≤ exp (s/2*x)} := by
    refine measureReal_mono ?_
    intro z hz
    exact exp_le_exp.mpr (by nlinarith [show s/2 < z from hz])
  have b : N.real (Set.Ioi (s/2))*exp (s^2/8) ≤ 1 := by
    apply le_of_mul_le_mul_left _ (exp_pos (s^2/8))
    rw [mul_one,mul_left_comm,←exp_add,show s^2/8+s^2/8 = s^2/4 by ring,mul_comm]
    exact (mul_le_mul_of_nonneg_left h (exp_nonneg _)).trans q
  have f := pow_le_pow_left₀ (show 0 ≤ s^2/16 by positivity)
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)) 2
  rw [sq (exp _),←exp_add,show s^2/16+s^2/16 = s^2/8 by ring] at f
  linarith only [b,mul_le_mul_of_nonneg_left f
    (show 0 ≤ N.real (Set.Ioi (s/2)) from measureReal_nonneg)]

theorem expand_band (sp : 0 < s) (hr : |r| ≤ 1/16) {z v : ℝ}
    (a : z ∈ band s) (b : r*z+√(1-r^2)*v ∈ band s) :
    s-8*|r| *s < v ∧ v ≤ 2*s+8*|r| *s := by
  have q := abs_le.mp (show |r*z| ≤ |r| *(2*s) by
    rw [abs_mul,abs_of_pos (sp.trans a.1)];exact mul_le_mul_of_nonneg_left a.2 (abs_nonneg _))
  have f := mul_le_mul_of_nonneg_right hr sp.le
  have a1 : 0 ≤ 1-r^2 := by rw [←sq_abs];nlinarith [abs_nonneg r]
  have m := Real.sq_sqrt a1
  have lo : 1-|r| ≤ √(1-r^2) := by
    nlinarith [sq_abs r,abs_nonneg r,Real.sqrt_nonneg (1-r^2),
      mul_le_mul_of_nonneg_left hr (abs_nonneg r)]
  have hi : √(1-r^2) ≤ 1 := by nlinarith [sq_nonneg r]
  have vp : 0 ≤ v := nonneg_of_mul_nonneg_right
    (by linarith [b.1,q.2] : 0 ≤ √(1-r^2)*v) (by linarith)
  have ub : v ≤ 4*s := by
    linarith [mul_le_mul_of_nonneg_right lo vp,mul_le_mul_of_nonneg_right hr vp,b.2,q.1]
  constructor
  · linarith [mul_le_mul_of_nonneg_right hi vp,b.1,q.2,mul_nonneg (abs_nonneg r) sp.le]
  · linarith [mul_le_mul_of_nonneg_right lo vp,b.2,q.1,
      mul_le_mul_of_nonneg_left ub (abs_nonneg r),mul_nonneg (abs_nonneg r) sp.le]

end GaussianPair
end HD44.Six
