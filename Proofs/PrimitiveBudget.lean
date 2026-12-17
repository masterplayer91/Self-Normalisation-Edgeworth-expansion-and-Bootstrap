import FactoredRows
import CubicBudget
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments Specification
variable {E:Type*} [NormedAddCommGroup E]
/-- The one-row cost after canceling the means of the linear and quadratic marks
and the covariance of the numerator mark. The coefficient 1 for the cubic
remainder is sufficient. -/
def primitiveCost (u s k:E):ℝ :=
  ‖k‖+‖s+k‖*(‖u+s+k‖+‖u‖)+‖u+s+k‖^3

theorem primitive_cost_truncated (u s k:E){a K:ℝ}(ha:0≤a)(cap:a≤K)
    (hU:‖u‖≤a)(hS:‖s‖≤a^2)(hK:‖k‖≤a^3):
    primitiveCost u s k≤(1+(1+K)*(2+K+K^2)+(1+K+K^2)^3)*a^3:=by
  have K0:=ha.trans cap
  have ax := mul_le_mul_of_nonneg_left cap ha
  have ax2:=mul_le_mul_of_nonneg_left cap (sq_nonneg a)
  have ax3:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha cap 2) ha
  have sk:‖s+k‖≤(1+K)*a^2:=by nlinarith only [norm_add_le s k,hS,hK,ax2]
  have r:‖u+s+k‖≤(1+K+K^2)*a:=by nlinarith only [norm_add_le (u+s) k,norm_add_le u s,hU,hS,hK,ax,ax3]
  have b:=mul_le_mul sk (add_le_add r hU) (by positivity) (by positivity)
  have c:=pow_le_pow_left₀ (norm_nonneg _) r 3
  unfold primitiveCost
  calc _ ≤ a^3+((1+K)*a^2)*((1+K+K^2)*a+a)+((1+K+K^2)*a)^3 :=add_le_add (add_le_add hK b) c
       _ = _ :=by ring

/-- For the Gaussian reference the scatter shift is deterministic and the cubic
shift zero. The Gaussian numerator can be unbounded. -/
theorem primitive_cost_reference (u s:E){h z:ℝ}(h0:0≤h)(h1:h≤1)(z0:0≤z)
    (uB:‖u‖≤h*z)(sB:‖s‖≤h^2):
    primitiveCost u s 0≤4*h^3*(1+z)^3:=by
  have sH:h^2≤h:=by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have r:= (norm_add_le u s).trans (add_le_add uB sB)
  have rr:‖u+s‖≤h*(1+z):=by nlinarith only [r,sH]
  have L:‖u+s‖+‖u‖≤h*(1+2*z):=by nlinarith only [rr,uB]
  have sg:=mul_le_mul sB L (by positivity) (by positivity)
  have cb:=pow_le_pow_left₀ (norm_nonneg _) rr 3
  simp only [primitiveCost,add_zero,norm_zero,zero_add]
  have zz:h^2*(h*(1+2*z))+(h*(1+z))^3≤4*h^3*(1+z)^3:=by
    nlinarith only [show 0≤h^3 by positivity,show 0≤h^3*z by positivity,show 0≤h^3*z^2 by positivity,show 0≤h^3*z^3 by positivity]
  exact (add_le_add sg cb).trans zz

theorem cubic_budget_of_four {p:ℕ}[NeZero p](P:Experiments.RowLaw p){M:ℝ}
    (mom:momentBound P 4 M):
    let A:=fun x:Vec p=>(1+‖x‖)^3
    Integrable A (P:Measure (Vec p)) ∧ (∫x,A x ∂(P:Measure (Vec p)))≤8*(1+p*M):=by
  intro A
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  obtain ⟨ifour,efour⟩:=sup_fourth P mom
  have B(x:Vec p): |A x|≤8*(1+‖x‖^4):=by
    simp only [A,abs_of_nonneg (by positivity:0≤(1+‖x‖)^3)]
    by_cases hx:‖x‖≤1
    · have H:1+‖x‖≤2:=by linarith
      have HH:=pow_le_pow_left₀ (by positivity) H 3
      nlinarith only [HH,show 0≤‖x‖^4 by positivity]
    · have H:1+‖x‖≤2*‖x‖:=by linarith
      have HH:=pow_le_pow_left₀ (by positivity) H 3
      have pp:=pow_le_pow_right₀ (le_of_not_ge hx) (by decide:3≤4)
      nlinarith only [HH,pp]
  have iB:=((integrable_const (μ:=(P:Measure (Vec p))) (1:ℝ)).add ifour).const_mul 8
  have iA:Integrable A (P:Measure (Vec p)):=by
    apply iB.mono' (show Continuous A from by dsimp [A];fun_prop).aestronglyMeasurable
    filter_upwards with x;exact B x
  refine ⟨iA, (integral_mono iA iB (fun x=>(le_abs_self _).trans (B x))).trans ?_⟩
  rw [integral_const_mul];simp only [Pi.add_apply];rw [integral_add (integrable_const _) ifour];simp;linarith
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.primitive_cost_truncated
#print axioms SelfNormalized.EmpiricalCalibration.primitive_cost_reference
#print axioms SelfNormalized.EmpiricalCalibration.cubic_budget_of_four
