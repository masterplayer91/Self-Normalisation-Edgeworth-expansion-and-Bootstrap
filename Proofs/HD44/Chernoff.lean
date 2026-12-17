import HD44.Deletion
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

variable {E : Type*} [MeasurableSpace E]
theorem sample_tail (Q : ProbabilityMeasure E) {f : E → ℝ} (fm : Measurable f)
    (cap : ∀ x, f x ≤ K) (mgf : (∫ x,exp (f x) ∂(Q:Measure E)) ≤ exp b) (t : ℝ) :
    (sample Q n).real {x | n*b + t ≤ ∑ i,f (x i)} ≤ exp (-t) := by
  let Z := fun x : Fin n → E => exp (∑ i,f (x i))
  have zm : Measurable Z := (Finset.measurable_sum _
    (fun i _ => fm.comp (measurable_pi_apply i))).exp
  have zi : Integrable Z (sample Q n) := by
    refine int_bdd _ zm (V:=exp (n*K)) ?_
    intro x; unfold Z;rw [abs_of_pos (exp_pos _)]
    exact exp_le_exp.mpr ((sum_le_sum (fun i _ => cap (x i))).trans_eq (by simp))
  have e : (∫ x,Z x ∂sample Q n) ≤ exp (n*b) := by
    unfold Z; rw [iid_mgf,exp_nat_mul]
    exact pow_le_pow_left₀ (integral_nonneg (fun x => exp_nonneg _)) mgf _
  have z := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun x => exp_nonneg _) zi (exp (n*b+t))
  simp only [Z,exp_le_exp] at z
  apply le_of_mul_le_mul_left _ (exp_pos (n*b+t))
  rw [←exp_add,add_neg_cancel_right]
  exact z.trans e

theorem exp_small (h : |u| ≤ 1) : exp u ≤ 1+u+u^2 := by
  have e := (abs_le.mp (Real.exp_bound h (n:=2) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial,sq_abs] at e
  nlinarith [sq_nonneg u]

theorem scale_four (x : ℝ) : x^4 ≤ 1+x^6 := by
  nlinarith only [mul_nonneg (sq_nonneg (x^2-1)) (show 0 ≤ x^2+1 by positivity),
    sq_nonneg x]

def core (H x : ℝ) : ℝ := if H < |x| then 0 else x

theorem prod_scale {H : ℝ} (vp : 0 < v) (vh : v*H^2 = 1)
    (x y : ℝ) : v * |core H x * core H y| ≤ 1 := by
  unfold core
  split_ifs <;> try simp
  rename_i hx hy
  rw [abs_mul]
  have e := mul_le_mul (le_of_not_gt hx) (le_of_not_gt hy) (abs_nonneg _)
    ((abs_nonneg _).trans (le_of_not_gt hx))
  rw [←sq] at e
  exact (mul_le_mul_of_nonneg_left e vp.le).trans_eq vh

theorem prod_err (x y : ℝ) : x^2*y^2 ≤ 2+x^6+y^6 := by
  nlinarith only [sq_nonneg (x^2-y^2),scale_four x,scale_four y,
    show (0:ℝ) ≤ x^6 by positivity, show (0:ℝ) ≤ y^6 by positivity]

theorem big_product {H x y : ℝ} (vp : 0 < v) (vh : v*H^2=1)
    (hp : 0 < H) (hx : H < |x|) :
    v*|x*y| ≤ v^2 * (2+x^6+y^6) := by
  have h : 1 ≤ v*x^2 := by
    have z := pow_le_pow_left₀ hp.le hx.le 2
    rw [sq_abs] at z
    exact vh.symm.le.trans (mul_le_mul_of_nonneg_left z vp.le)
  have q : (|x*y|) * x^2 ≤ 2+x^6+y^6 := by
    rw [abs_mul]
    have z : (|x| * |y|)^2 = x^2*y^2 := by rw [mul_pow,sq_abs,sq_abs]
    nlinarith only [sq_nonneg (x^2-|x| * |y|),z,scale_four x,prod_err x y,
      show (0:ℝ) ≤ y^6 by positivity]
  have j' := mul_le_mul_of_nonneg_left h (show 0 ≤ v*|x*y| by positivity)
  nlinarith only [j',mul_le_mul_of_nonneg_left q (sq_nonneg v)]

theorem pair_exp {H : ℝ} (vp : 0 < v) (vh : v*H^2=1)
    (hp : 0 < H) (sv : |s| = v) (x y : ℝ) :
    exp (s * (core H x * core H y)) ≤
      1 + s*(x*y) + v^2 * (2+x^6+y^6) := by
  by_cases h : H < |x| ∨ H < |y|
  · have z : v*|x*y| ≤ v^2 * (2+x^6+y^6) := by
      rcases h with hx|hy
      · exact big_product vp vh hp hx
      · simpa only [mul_comm y x,add_right_comm _ (y^6)] using
          (big_product (x:=y) (y:=x) vp vh hp hy)
    have ze : core H x * core H y = 0 := by
      rcases h with hx|hy
      · simp [core,hx]
      · simp [core,hy]
    rw [ze,mul_zero,exp_zero]
    have e := neg_le_abs (s*(x*y))
    rw [abs_mul,sv] at e
    linarith
  have h' := not_or.mp h
  have z := prod_scale vp vh x y
  simp only [core,if_neg h'.1,if_neg h'.2] at z ⊢
  refine (exp_small (by rw [abs_mul,sv];exact z)).trans (add_le_add le_rfl ?_)
  rw [mul_pow,←sq_abs s,sv,mul_pow]
  exact mul_le_mul_of_nonneg_left (prod_err x y) (sq_nonneg v)

end HD44.Six
