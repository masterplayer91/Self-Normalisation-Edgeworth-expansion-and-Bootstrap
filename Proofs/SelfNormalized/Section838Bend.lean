import SelfNormalized.Section838Taylor
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
def bendCost (κ U η c H:ℝ) := jointBudget κ U η 1 * (c*H)^2
theorem Central.bend [NeZero p] (h:Central P F M κ U η (height η p) s)
    (cp:0<c) (low:√(logSize 1 p)/c≤diff P F s)
    (bn:0≤b) (small:c*H*√b≤1) {j:ℝ} (hj:|j|≤H*√b):
    |gaussianMaxCDF F (s+j/diff P F s)-gaussianMaxCDF F s-j|≤bendCost κ U η c H*b:=by
  let f:=diff P F s
  let l:=√(logSize 1 p)
  have lp:0<l:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one _ _))
  have fp:0<f:=(div_pos lp cp).trans_le low
  have a:l/f≤c:=(div_le_iff₀ fp).mpr (by rw [mul_comm];exact (div_le_iff₀ cp).mp low)
  have d:|l*(j/f)| ≤ c*H*√b:=by
    rw [show l*(j/f)=l/f*j by ring,abs_mul,abs_of_pos (div_pos lp fp),mul_assoc]
    exact mul_le_mul a hj (abs_nonneg _) cp.le
  have z:s-(s+j/f)≤1/l:=by
    rw [le_div_iff₀ lp]
    linarith only [(abs_le.mp (d.trans small)).1]
  have e:=h.taylor zero_le_one z
  rw [add_sub_cancel_left,mul_div_cancel₀ j fp.ne'] at e
  refine e.trans ?_
  have jn:=jnn κ U η 1
  have bd:=sq_le_sq.mpr (d.trans (le_abs_self _))
  rw [mul_pow (c*H),sq_sqrt bn] at bd
  unfold bendCost
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left bd jn

theorem mark_margin {f h A C:ℝ} (cn:0≤C) (an:0≤A) (bn:0≤b)
    (fp:0<f) (upper:f≤C*√D) (dn:0<D) (h₀:h=12*C*√A*√b):
    f*(6*√(A*b/D))≤h/2:=by
  rw [h₀,sqrt_div (mul_nonneg an bn),sqrt_mul an]
  refine (mul_le_mul_of_nonneg_right upper (by positivity : 0≤6*(√A*√b/√D))).trans_eq ?_
  have dp:=sqrt_pos.mpr dn
  field_simp;ring

theorem secant_margin {f:ℝ} (cp:0<c) (lp:0<L) (low:L/c≤f)
    (small:c*H*√b≤1/2):
    3*(H*√b)≤2*f*(s-(s-1/L)):=by
  have d:H*√b≤(1/2)/c:=(le_div_iff₀ cp).mpr (by linarith only [small])
  rw [sub_sub_cancel,mul_one_div]
  have e:1/c≤f/L:=(div_le_div_iff₀ cp lp).mpr (by linarith only [(div_le_iff₀ cp).mp low])
  rw [mul_div_assoc]
  rw [show (1:ℝ)/2/c=(1/2)*(1/c) by ring] at d
  linarith only [e,d,one_div_pos.mpr cp]
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
