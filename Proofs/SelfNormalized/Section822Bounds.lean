import SelfNormalized.Section822Spectrum
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {K B E c R u:ℝ}
def fare (c K E R:ℝ) (i:ℕ) := cost c*(64*(2*K)^i + E)*R
def leading (c K E R:ℝ) :=
  exp 1 * (fare c K E R 4 + 16*K^4) + (exp 1 * fare c K E R 3)^2

theorem rate_pos' (n p:ℕ) [NeZero n] [NeZero p] : 0<rate n p := by
  rw [rate_sqrt_form]
  have u:=zero_lt_one.trans_le (logSize_ge_one n p)
  have v:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  positivity

theorem fare_nn (c:ℝ) (kn:0≤K) (en:0≤E) (rn:0≤R) (i:ℕ) : 0≤fare c K E R i :=
  mul_nonneg (mul_nonneg (cost_nn _) (by positivity)) rn

theorem scales (n p:ℕ) [NeZero n] [NeZero p] (kn:0≤K) :
    let D:=logSize n p
    let r:=rate n p
    n * (K*√D/√n)^3 = K^3*r ∧
    n * (K*√D/√n)^4 ≤ K^4*r^2 ∧
    n * ((K*√D)^2/n)^2 ≤ K^4*r^2 ∧ K*√D/√n ≤ K*r := by
  intro D r
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have r2:r^2=D^3/n:=rate_squared
  have r1:r=D*√D/√n:=rate_sqrt_form
  have q: K^4*D^2/n ≤ K^4*r^2 := by
    rw [r2,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ du (by decide:2≤3)) (by positivity)) np.le
  refine ⟨?_,le_trans (le_of_eq ?_) q,le_trans (le_of_eq ?_) q,?_⟩
  · rw [r1,div_pow,mul_pow,pow_succ (√D) 2,pow_succ (√(n:ℝ)) 2,sq_sqrt dn,sq_sqrt np.le]
    field_simp;ring
  · rw [div_pow,mul_pow,show 4=2*2 by rfl,pow_mul (√D),pow_mul (√(n:ℝ)),sq_sqrt dn,sq_sqrt np.le]
    field_simp;ring
  · rw [div_pow,mul_pow,sq_sqrt dn];field_simp;ring
  · rw [r1,←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right kn du).trans_eq (by ring : K*D=K*D)
      |> fun e=> (mul_le_mul_of_nonneg_right e (sqrt_nonneg D)).trans_eq (by ring)) sp.le

end OrdinaryWildThreeHalves.EvenFit.Signed
