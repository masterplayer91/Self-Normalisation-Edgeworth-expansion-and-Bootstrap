import SelfNormalized.Section819MaskOrthant
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

def maskScale (L V H:ℝ):=(8*H^2+65+L)*(1+V)^2

theorem mask_scale_nn (V H:ℝ)(lp:0≤L):0≤maskScale L V H:=by
  unfold maskScale; positivity

theorem mask_scale (k:ℕ) {V:ℝ} (d1:1≤D) (tu:|t|≤V*√D) (ln:0≤L) (h:ℝ):
    slopeCoeff k ((1+|t|)*(1+k)*h) t L ≤
    (exp 4)^k * (maskScale L V h * D):=by
  let m:=1+(k:ℝ)
  let q:=1+|t|
  have a:1≤m:=by unfold m;simp
  have b:1≤q:=le_add_of_nonneg_right (abs_nonneg t)
  have sp:1≤√D:=one_le_sqrt.mpr d1
  have j:q≤(1+V)*√D:=by unfold q;linarith
  have f:q^2≤(1+V)^2*D:=(pow_le_pow_left₀ (zero_le_one.trans b) j 2).trans_eq
    (by rw [mul_pow,sq_sqrt (zero_le_one.trans d1)])
  have g:1≤q^2*m^2:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ b) (one_le_pow₀ a)
  have r:t^2≤q^2*m^2:=by
    refine le_trans ?_ (le_mul_of_one_le_right (sq_nonneg q) (one_le_pow₀ a))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t)
      (show |t|≤q by unfold q;linarith) 2
  have u:2*(4*(q*m*h)^2+32)+L+t^2≤(8*h^2+65+L)*(q^2*m^2):=by
    linarith only [g,r,mul_le_mul_of_nonneg_left g ln]
  have me:m^4≤exp 4^k:=by
    have z:m≤exp k:=by unfold m;rw [add_comm];exact add_one_le_exp _
    refine (pow_le_pow_left₀ (zero_le_one.trans a) z 4).trans_eq ?_
    rw [←exp_nat_mul,←exp_nat_mul];norm_num [mul_comm]
  refine (mul_le_mul (show (k:ℝ)^2+k≤m^2 by unfold m;nlinarith [Nat.cast_nonneg (α:=ℝ) k])
    u (by positivity) (sq_nonneg _)).trans ?_
  unfold maskScale
  rw [mul_assoc (8*h^2+65+L)]
  refine le_trans ?_ (mul_le_mul me (mul_le_mul_of_nonneg_left f
    (show 0≤8*h^2+65+L by positivity)) (by positivity) (by positivity))
  exact le_of_eq (by ring)

end OrdinaryWildThreeHalves.EvenFit
