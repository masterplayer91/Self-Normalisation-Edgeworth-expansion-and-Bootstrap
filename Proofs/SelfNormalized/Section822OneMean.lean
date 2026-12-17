import SelfNormalized.Section822OneBudget
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge


/-- Small-rate threshold paying for the mean of the truncated squares. -/
def deletionRadius4 (M c:ℝ):=min 1 (c^2/(2*(1+M)*bootstrapNumeral))

theorem deletionRadius4_pos (mn:0≤M) (cp:0<c):0<deletionRadius4 M c:=by
  unfold deletionRadius4 bootstrapNumeral;positivity

theorem mean_budget4 [NeZero n] [NeZero p]
    (mn:0≤M) (cp:0<c) (small:rate n p≤deletionRadius4 M c):
    let D:=logSize n p
    let m:ℝ:=truncOrder (rate n p)
    M/(c*√(n:ℝ)/(m*D))^2 ≤ (1/(m*D))/2:=by
  intro D m
  let r:=rate n p
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have rp:0<r:=positive_rate n p
  have ru:r≤1:=small.trans (min_le_left ..)
  have m1:1≤m:=(order_dimension_bound n p ru).1
  have mp:0<m:=zero_lt_one.trans_le m1
  have b:0<bootstrapNumeral:=by unfold bootstrapNumeral;positivity
  have z:m^3*r^2≤bootstrapNumeral*r:=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ m1 (by decide:3≤8)) (sq_nonneg r)).trans
       (truncation_budget_linear rp ru)
  have y:r*(2*(1+M)*bootstrapNumeral)≤c^2:=(le_div_iff₀ (by positivity)).mp (small.trans (min_le_right ..))
  have w:2*M*(m^3*r^2)≤c^2:=by
    refine (mul_le_mul_of_nonneg_left z (by positivity)).trans ?_
    linarith only [y,mul_nonneg b.le rp.le]
  have e:r^2=D^3/n:=rate_squared
  rw [e] at w
  rw [div_pow,mul_pow,sq_sqrt np.le]
  field_simp at w ⊢
  rw [div_le_iff₀ np] at w
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [w]

end OrdinaryWildThreeHalves.EvenFit.One
