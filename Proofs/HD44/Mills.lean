import HD44.RampLower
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
open Wild45 (setAt)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
  {f : E → ℝ} {Q : Fin n → ProbabilityMeasure E} {Y : Fin n → E → ℝ}
  {g : (Fin n → E) → ℝ} {i : Fin n}

theorem prod_mgf (Q : Fin n → ProbabilityMeasure E) {c : Fin n → ℝ}
    (h : ∀ i, Z (Q i:Measure E) (Y i) ≤ exp (c i)) :
    Z (indRows Q) (total Y) ≤ exp (∑ i,c i) := by
  rw [productZ,Real.exp_sum]
  exact prod_le_prod (fun i _ => integral_nonneg fun _ => exp_nonneg _) (fun i _ => h i)

theorem exponential_tail (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (mg : Z (indRows Q) (total Y) ≤ exp a) (T : ℝ) :
    (indRows Q).real (tail Y T) ≤ exp (a-T) := by
  have r := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun x => exp_nonneg _)
    ((bd_total m).ex.int (indRows Q)) (exp T)
  simp only [exp_le_exp] at r
  apply le_of_mul_le_mul_left _ (exp_pos T)
  rw [←exp_add,add_sub_cancel]
  exact r.trans mg

theorem sharp (Q : Fin n → ProbabilityMeasure E) (m : ∀ i,BD (Y i))
    (hb : ∀ j x, |Y j x| ≤ B) (sp : 0 < s)
    (lo : ∀ d : Fin n → ℝ, s^2/2 ≤ ∑ i,∫ z,(Y i z-d i)^2 ∂(Q i:Measure E))
    (hi : (∑ i,∫ z,Y i z^2 ∂(Q i:Measure E)) ≤ 2*s^2)
    (mg : Z (indRows Q) (total Y) ≤ exp a) (T : ℝ) :
    s*(indRows Q).real (tail Y T) ≤ (2*exp (2*B)+1)*exp (a-T+4*B) := by
  have e := (bd_total m).ex
  have y := bd_total (bdY Q m)
  have f := (bd_total m).ramp_of B T
  let μ := indRows Q
  have z : 0 ≤ Z μ (total Y) := integral_nonneg fun _ => exp_nonneg _
  have c := score_bounds Q m hb T
  have b := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (lo (drift Q Y)) (exp_nonneg (T-4*B))) (measureReal_nonneg (μ:=μ)
      (s:=tail Y T))).trans c.1
  have h := c.2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hi (exp_nonneg _)) z)
  let X := total (restY Q Y)
  let S := total Y
  let Zx := fun x => exp (S x)
  have pt (x) : (2*s)*(Zx x*X x*ramp B T (S x)) ≤ Zx x*X x^2 + Zx x*s^2 := by
    have w := ramp_unit B T (S x)
    have w' := pow_le_pow_left₀ (abs_nonneg _) w 2
    rw [sq_abs,one_pow] at w'
    have ze : 0 ≤ Zx x := exp_nonneg _
    nlinarith only [mul_nonneg ze (sq_nonneg (X x-s*ramp B T (S x))),
      mul_le_mul_of_nonneg_left w' (mul_nonneg ze (sq_nonneg s))]
  have u := integral_mono ((((e.mul y).mul f).int μ).const_mul (2*s))
    (((e.mul y.sq).int μ).add ((e.int μ).mul_const (s^2))) pt
  simp only [Pi.add_apply] at u
  rw [integral_const_mul,integral_add ((e.mul y.sq).int μ) ((e.int μ).mul_const (s^2)),
    integral_mul_const] at u
  change _ ≤ exp (2*B)*(2*s^2)*(∫ x,exp (total Y x) ∂indRows Q) at h
  have v : exp (T-4*B) * s^2 * (s*μ.real (tail Y T)) ≤
      s^2*(2*exp (2*B)+1)*Z μ (total Y) := by
    unfold Z μ at *
    linarith only [mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ 2*s),u,h]
  refine le_of_mul_le_mul_left ?_ (mul_pos (exp_pos (T-4*B)) (pow_pos sp 2))
  refine v.trans ((mul_le_mul_of_nonneg_left mg (by positivity)).trans_eq ?_)
  rw [show exp a = exp (T-4*B)*exp (a-T+4*B) by rw [←exp_add];congr 1;ring]
  ring
end Mill

end HD44.Six
