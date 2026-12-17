import SelfNormalized.Section822Bounds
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
variable [NeZero n] [NeZero p]

theorem fees (kn:0≤K) (en:0≤E) (rn:0≤R) (c:ℝ)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2) :
    let r:=rate n p
    let V:=K*√(logSize n p)
    n*rawFee n V B c R 3 ≤ fare c K E R 3*r ∧
    n*rawFee n V B c R 4 ≤ fare c K E R 4*r^2 := by
  intro r V
  have rp:=rate_pos' n p
  have bu:n*B≤E*r:=bc.trans (mul_le_mul_of_nonneg_left
    (show (rate n p)^2≤rate n p by nlinarith) en)
  have cn:=cost_nn c
  have a:=scales n p (show 0≤2*K by positivity)
  have f(i:ℕ)(y:ℝ)(v:n*(2*K*√(logSize n p)/√n)^i≤(2*K)^i*y) (bb:n*B≤E*y):
      n*rawFee n V B c R i ≤ fare c K E R i*y := by
    have d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
       (add_le_add (mul_le_mul_of_nonneg_left v (by norm_num:(0:ℝ)≤64)) bb) cn) rn
    unfold rawFee fee fare V
    convert d using 1 <;>ring
  exact ⟨f 3 r a.1.le bu,f 4 (r^2) a.2.1 bc⟩

theorem bill_bound (kn:0≤K) (en:0≤E) (rn:0≤R) (bn:0≤B) (c:ℝ)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2) :
    bill n (K*√(logSize n p)) B c R ≤ leading c K E R * (rate n p)^2 := by
  obtain ⟨u,v⟩:=fees kn en rn c ru bc
  have t:=(scales n p kn).2.2.1
  have f:0≤(n:ℝ)*rawFee n (K*√(logSize n p)) B c R 3:=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (fee_nn _ (by positivity) bn _) rn)
  have g:=pow_le_pow_left₀ f u 2
  unfold bill leading packet
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (exp 1)),
    mul_le_mul_of_nonneg_left t (exp_nonneg 1),mul_le_mul_of_nonneg_left v (exp_nonneg 1)]

end OrdinaryWildThreeHalves.EvenFit.Signed
