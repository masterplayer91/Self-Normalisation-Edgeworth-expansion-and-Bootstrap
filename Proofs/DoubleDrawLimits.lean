import DoubleDrawRoots
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability Occupancy Real
variable {n p : ℕ}

open RareColumns

lemma cube_width : Tendsto (fun n => width n ^ 3 / sqrt n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_rpow_atTop (3/2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  change (log n)^(3/2:ℝ)/(n:ℝ)^(1/2:ℝ) = (sqrt (log n))^3 / sqrt n
  rw [sqrt_eq_rpow,sqrt_eq_rpow,← Real.rpow_natCast (_ ^ ((1:ℝ)/2)) 3,←Real.rpow_mul hl]
  norm_num

lemma eventual_range : ∀ᶠ n in atTop,
    RangeOK n (width n) (PolynomialScales.t n) (PolynomialScales.A n) ∧
    scale n (width n)*(1+(10*width n)^2) ≤ 1/16 := by
  have hg : Tendsto (fun n : ℕ => log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hr : Tendsto (fun n:ℕ=> (log n)^(1/16:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/16)).comp hg
  filter_upwards [eventually_gt_atTop 0,hg.eventually_gt_atTop 0,hr.eventually_ge_atTop 2000,
    width_growth.eventually_ge_atTop 1,PolynomialScales.spike_growth.eventually_gt_atTop 0,
    PolynomialScales.threshold_rel_spike.eventually (gt_mem_nhds (show (0:ℝ)<1/10 by norm_num)),
    PolynomialScales.spike_per_row_vanishes.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num)),
    cube_width.eventually (gt_mem_nhds (show (0:ℝ)<1/100000 by norm_num))]
    with n hn hl hr ht hL hg hc hu
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hs := sqrt_pos_of_pos hp
  have h3 := (div_lt_iff₀ hs).mp hu
  have h1 : width n ≤ width n ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ ht (show 1 ≤ 3 by norm_num)
  constructor
  · refine ⟨hn,ht,?_,?_,?_,?_⟩
    · calc
        _ ≤ (log n)^(1/16:ℝ)*width n := mul_le_mul_of_nonneg_right hr (by linarith)
        _ = _ := by
          rw [width,sqrt_eq_rpow,← Real.rpow_add hl,PolynomialScales.t]; norm_num
    · have h10 : 10*PolynomialScales.t n ≤ PolynomialScales.L n := by
        linarith [(div_lt_iff₀ hL).mp hg]
      rw [PolynomialScales.A,mul_comm (sqrt _)]
      exact mul_le_mul_of_nonneg_right h10 hs.le
    · simpa using ((div_lt_iff₀ hp).mp hc).le
    · unfold noiseSize
      have hb : 100 * width n ≤ sqrt n / 8 := by linarith
      have h := mul_le_mul_of_nonneg_right hb hs.le
      nlinarith [sq_sqrt hp.le]
  · rw [scale,div_mul_eq_mul_div,div_le_iff₀ hs]
    nlinarith

def exceptionPrice (n : ℕ) : ℝ :=
  (size n:ℝ)*((2*n+12)*cheap (width n)) + collisionPrice n + 3*exp (-10*width n)

lemma collision_decay (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ log n) (hw : 12 ≤ width n) :
    collisionPrice n ≤ exp (-10*width n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have h0 := (rate_constraints hn hl).1
  have hr : (n:ℝ)*cellRate n ≤ 1/n := by
    have hb := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hl (n:=2))
      (show 1 ≤ sqrt (log n) from Real.one_le_sqrt.mpr hl)
    have hlog : 0 < log n := by linarith
    unfold cellRate
    rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) hp]
    nlinarith [mul_le_mul_of_nonneg_left hb (sq_nonneg (n:ℝ))]
  have hw2 : width n ^ 2 = log n := sq_sqrt (by linarith)
  calc
    collisionPrice n = (size n*n*cellRate n) * (n*cellRate n) := by unfold collisionPrice; ring
    _ ≤ exp (width n) * (1/n) := mul_le_mul
      ((mass_scale hn hl).trans (by linarith [add_one_le_exp (width n)]))
      hr (by positivity) (exp_pos _).le
    _ = exp (width n - width n ^ 2) := by rw [hw2,exp_sub,exp_log hp]; ring
    _ ≤ _ := exp_le_exp.mpr (by nlinarith)

lemma noise_decay (hn : 2 ≤ (n:ℝ)) (hl : 1 ≤ log n) (hw : 12 ≤ width n) :
    (size n:ℝ)*((2*n+12)*cheap (width n)) ≤ 28 * exp (-10*width n) := by
  have hp : 0 < (n:ℝ) := by linarith
  have lp : 0 < log n := by linarith
  have hs : size n = RareColumns.dim n :=
    max_eq_right (Nat.ceil_pos.mpr (mul_pos hp (pow_pos lp _)))
  have hc : (size n:ℝ) ≤ n*(log n)^3 + 1 := by
    rw [hs]
    exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n:ℝ)*(log n)^3)).le
  have hsize : (size n:ℝ) ≤ 2*(n:ℝ)^4 := by
    have h := pow_le_pow_left₀ lp.le (show log n ≤ n by linarith [log_le_sub_one_of_pos hp]) 3
    nlinarith [mul_le_mul_of_nonneg_left h hp.le,one_le_pow₀ (show 1 ≤ (n:ℝ) by linarith) (n:=4)]
  have hh : 0 ≤ cheap (width n) := (exp_pos _).le
  have hw2 : width n ^ 2 = log n := sq_sqrt lp.le
  calc
    _ ≤ (2*(n:ℝ)^4)*((14*n)*cheap (width n)) :=
      mul_le_mul hsize (mul_le_mul_of_nonneg_right (by linarith) hh) (by positivity) (by positivity)
    _ = 28 * ((n:ℝ)^5*cheap (width n)) := by ring
    _ = 28 * exp (5*width n^2 + -10*width n^2) := by
      rw [exp_add,show (5:ℝ)*width n^2 = (5:ℕ)*(log n) by rw [hw2];norm_num,exp_nat_mul,exp_log hp]
      rfl
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) (by norm_num)

theorem exception_decay : Tendsto
    (fun n => ENNReal.ofReal (exceptionPrice n) / ENNReal.ofReal (radius n)) atTop (𝓝 0) := by
  have bd : Tendsto (fun n => ENNReal.ofReal (64*exp (-(6*width n)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (64*0)).comp
        ((Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (width_growth.const_mul_atTop (show (0:ℝ)<6 by norm_num))).const_mul 64)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ≥0∞))
    tendsto_const_nhds bd (Eventually.of_forall (fun _ => zero_le _))
  have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,hg.eventually_ge_atTop 1,width_growth.eventually_ge_atTop 12]
    with n hn hl hw
  have hnR : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : 0 < radius n := by unfold radius; positivity
  rw [← ENNReal.ofReal_div_of_pos hp]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_iff₀ hp,radius]
  calc
    _ ≤ 32 * exp (-10*width n) := by
      unfold exceptionPrice
      linarith [noise_decay hnR hl hw,collision_decay hnR hl hw]
    _ = _ := by
      rw [show -10*width n = -(6*width n) + -4*width n by ring,exp_add]; ring
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.exception_decay
