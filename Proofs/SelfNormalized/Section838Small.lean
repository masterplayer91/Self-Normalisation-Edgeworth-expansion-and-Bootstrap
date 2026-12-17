import SelfNormalized.Section838Size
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
theorem log_mono (n p:ℕ) : logSize 1 p≤logSize n p:=by
  unfold logSize;rw [Nat.cast_one,log_one];linarith only [Real.log_natCast_nonneg n]

def tolerance (Z η:ℝ):= η^2/(1+Z^2)
theorem tol_pos (Z:ℝ) (ep:0<η):0<tolerance Z η:=by unfold tolerance;positivity

theorem small_regime [NeZero p] {Z:ℝ} (ep:0<η)
    (u:logSize n p^3/n≤tolerance Z η):
    Z*((√(logSize 1 p))^3/√(n:ℝ))≤η:=by
  have nn:0≤logSize 1 p:=zero_le_one.trans (logSize_ge_one _ _)
  have a:((√(logSize 1 p))^3/√(n:ℝ))^2 ≤ logSize n p^3/n:=by
    rw [div_pow,←pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt nn,sq_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ nn (log_mono n p) _) (Nat.cast_nonneg _)
  refine le_of_sq_le_sq ?_ ep.le
  rw [mul_pow]
  have b:=(le_div_iff₀ (by positivity:0<1+Z^2)).mp (a.trans u)
  linarith only [b,sq_nonneg ((√(logSize 1 p))^3/√(n:ℝ))]

theorem outside_regime {Z R u a:ℝ} (ep:0<η)
    (big:tolerance Z η≤R) (u0:0≤u) (u1:u≤1) (a0:0≤a) (a1:a≤1):
    |u-a|≤(tolerance Z η)⁻¹*R:=by
  refine (show |u-a|≤1 from abs_le.mpr ⟨by linarith,by linarith⟩).trans ?_
  rw [inv_mul_eq_div,one_le_div (tol_pos _ ep)]
  exact big
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
