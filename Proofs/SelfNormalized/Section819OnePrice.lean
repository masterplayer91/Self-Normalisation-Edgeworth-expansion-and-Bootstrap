import SelfNormalized.Section819OneWeights
import SelfNormalized.Section814Omit6
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

/-- Multiplying the sixth-moment deletion price by a deliberately loose
D² still costs at most a constant times (D³/n)². -/
def sixthConst (A c:ℝ):=
  A/c^6 + A^2/(2*c^12)*((40:ℝ)^8*exp 1)^2 + 2*A^2/c^8*((40:ℝ)^8*exp 1)^2

theorem scaled_price {A c D m n r:ℝ} (an:0≤A) (cp:0<c) (dp:1≤D) (mp:1≤m)
    (np:0<n) (eq:r^2=D^3/n) (cap:m^8*r^2≤40^8*exp 1) :
    (A * D ^ 3 / (c ^ 6 * n ^ 2) + A ^ 2 * m ^ 12 * D ^ 6 / (2 * c ^ 12 * n ^ 4) +
      2 * A ^ 2 * m ^ 10 * D ^ 10 / (c ^ 8 * n ^ 4))*D^2 ≤ sixthConst A c * (r^2)^2:=by
  have d:=zero_le_one.trans dp
  have h:=zero_le_one.trans mp
  have q:=pow_le_pow_left₀ (by positivity) cap 2
  rw [eq] at q ⊢
  unfold sixthConst
  rw [add_mul,add_mul,add_mul,add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · exact (show A * D ^ 3 / (c ^ 6 * n ^ 2)*D^2=A/(c^6*n^2)*D^5 by ring).le.trans
      ((mul_le_mul_of_nonneg_left (pow_le_pow_right₀ dp (by decide:5≤6))
      (by positivity)).trans_eq (by ring))
  · apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q
      (show 0≤A^2/(2*c^12) by positivity)) (sq_nonneg (D^3/n)))
    have b:=mul_le_mul (pow_le_pow_right₀ mp (by decide:12≤16))
      (pow_le_pow_right₀ dp (by decide:8≤12)) (by positivity) (by positivity)
    refine le_trans (le_of_eq (by ring :
      A ^ 2 * m ^ 12 * D ^ 6 / (2 * c ^ 12 * n ^ 4)*D^2 =
      A^2 / (2*c^12*n^4) * (m^12*D^8))) ?_
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring)
  · apply le_trans _ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left q
      (show 0≤2*A^2/c^8 by positivity)) (sq_nonneg (D^3/n)))
    have b:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ mp (by decide:10≤16))
      (show 0≤D^12 by positivity)
    refine le_trans (le_of_eq (by ring :
      2 * A ^ 2 * m ^ 10 * D ^ 10 / (c ^ 8 * n ^ 4)*D^2 =
      (2*A^2 / (c^8*n^4)) * (m^10*D^12))) ?_
    exact (mul_le_mul_of_nonneg_left b (by positivity)).trans_eq (by ring)

theorem sixth_price [NeZero n] [NeZero p] {A:ℝ} (an:0≤A) (cp:0<c) (ru:rate n p≤1):
    price6 n p A c * logSize n p^2 ≤ sixthConst A c * (rate n p^2)^2:=by
  have rp:0<rate n p:=by
    have en:=zero_lt_one.trans_le (logSize_ge_one n p)
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    rw [rate_sqrt_form];positivity
  have mp:1≤(truncOrder (rate n p):ℝ):=by exact_mod_cast (order_drop rp ru).1
  exact (mul_le_mul_of_nonneg_right (price6_le an cp) (sq_nonneg _)).trans
    (scaled_price an cp (logSize_ge_one n p) mp (by exact_mod_cast NeZero.pos n) rate_squared (truncation_budget rp ru))

end OrdinaryWildThreeHalves.EvenFit.One
