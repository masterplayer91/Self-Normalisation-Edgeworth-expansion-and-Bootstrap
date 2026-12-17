import SelfNormalized.Section822Budget
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open Section813 Motion
set_option maxHeartbeats 2400000
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {n p k:ℕ} {a L W u r b ρ κ U s:ℝ}

namespace Tiny
variable [NeZero n] [NeZero p]

theorem fit_small (bp:0<b) (ln:0≤L) (cp:0<cushion (slack ρ))
    (small:2*b*(1+L)/cushion (slack ρ)*((k:ℝ)+1)^1*rate n p≤1):
    2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n:=by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have t:√(k:ℝ)≤(k:ℝ)+1:=by
    have a:(k:ℝ)≤((k:ℝ)+1)^2:=by nlinarith only [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    exact (sqrt_le_sqrt a).trans_eq (sqrt_sq (by positivity))
  have j:√D≤D*√D:=le_mul_of_one_le_left (sqrt_nonneg _) du
  have l:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul t j (sqrt_nonneg _) (by positivity)) (show 0≤1+L by positivity))
    (show 0≤2*b by positivity)
  refine l.trans ?_
  rw [pow_one,rate_sqrt_form] at small
  have r: 2*b*(((k:ℝ)+1)*(D*√D)*(1+L))/(cushion (slack ρ)*√n) ≤1:=by
    refine le_trans ?_ small
    unfold D
    exact le_of_eq (by ring)
  exact (div_le_one (by positivity)).mp r

theorem bulk_small (ap:0<a) (small:26/a*((k:ℝ)+1)^1*rate n p^2≤1):
    26*k*logSize n p≤a*n:=by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have d:D≤D^3:=by simpa using (pow_le_pow_right₀ du (by decide:1≤3))
  have l:=mul_le_mul (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one:(k:ℝ)≤k+1) (by norm_num:(0:ℝ)≤26))
    d dn (by positivity)
  refine l.trans ?_
  rw [pow_one,rate_squared] at small
  have r: 26*((k:ℝ)+1)*D^3/(a*n) ≤1:=by
    refine le_trans ?_ small
    unfold D
    exact le_of_eq (by ring)
  exact (div_le_one (by positivity)).mp r

theorem price_small (ln:0≤L) (ur:u*r≤1/16)
    (small:u^2*L*((k:ℝ)+1)^1*exp (((k:ℝ)+1)/16)*rate n p^2≤1):
    (k+1)*exp (u*(k+1)*r)*u^2*(rate n p)^2*L≤logSize n p:=by
  have v:u*((k:ℝ)+1)*r≤((k:ℝ)+1)/16:=by
    linarith only [mul_le_mul_of_nonneg_right ur (by positivity : 0≤(k:ℝ)+1)]
  have b:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr v)
    (show 0≤u^2*L*((k:ℝ)+1)^1 by positivity)
  refine le_trans ?_ (((mul_le_mul_of_nonneg_right b (sq_nonneg (rate n p))).trans small).trans
    (logSize_ge_one n p))
  exact le_of_eq (by ring)

end Tiny
end OrdinaryWildThreeHalves.EvenFit.Signed
