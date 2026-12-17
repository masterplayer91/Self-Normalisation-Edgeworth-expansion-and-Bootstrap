import Theorem43SingleEven
import SelfNormalized.Section814Space3
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

namespace Drop
theorem triple_plane {t:ℝ} (mn:0≤M) (tp:0<t) (m:ℕ) [NeZero m] :
    space3Price M m t ≤ 3*(1+21*M)*(t+1)*planeTailPrice (8*(1+M)) m t:=by
  let W:=8*(1+M)
  let H:=4096*(planeCut M)^2
  let T:=1024*(planeCut W)^2
  let A:=8*canonicalConstant*(1+81*M)*(t+1)^3/√m
  let B:=8*canonicalConstant*(1+16*W)*(t+1)^3/√m
  have mp:0<(m:ℝ):=by exact_mod_cast NeZero.pos m
  have sp:=sqrt_pos.mpr mp
  have hp:0<H:=by unfold H planeCut;positivity
  have hs:H≤T:=by unfold H T planeCut W;nlinarith only [mn,sq_nonneg M]
  have head:exp (-(m:ℝ)/H)≤exp (-(m:ℝ)/T):=exp_le_exp.mpr (by
    rw [neg_div,neg_div,neg_le_neg_iff];exact div_le_div_of_nonneg_left mp.le hp hs)
  have ab:A≤B:=by
    have wz:0≤8*canonicalConstant:=by unfold canonicalConstant;positivity
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by unfold W;linarith) wz) (by positivity)) sp.le
  have bound:exp (A + 1-t^2/2) ≤ exp (B + 1-t^2/2):=exp_le_exp.mpr (by linarith only [ab])
  have eq:space3Price M m t=18*exp (-(m:ℝ)/H)+
      64*(1+21*M)*exp 1*(t+1)^3*exp (A+1-t^2/2):=by
    unfold space3Price
    have id:√((m:ℝ)/4)=√m/2:=by rw [sqrt_div mp.le,show √(4:ℝ)=2 by norm_num [Real.sqrt_eq_iff_eq_sq]]
    have sq:(√m)^2=(m:ℝ):=sq_sqrt mp.le
    rw [id,show (m:ℝ)*(canonicalConstant*(1+81*M)*((t+1)/(√m/2))^3)=A by
      unfold A;field_simp;rw [pow_succ (√m) 2,sq];ring]
    rw [show A+1-t^2/2=A-(t^2/2-1) by ring,Real.exp_sub A (t^2/2-1)]
    simp only [H];congr 1
    field_simp;rw [pow_succ (√m) 2,sq];ring
  rw [eq,planeTailPrice];conv_rhs => rw [mul_add]
  apply add_le_add
  · change 18*exp (-(m:ℝ)/H) ≤ 3*(1+21*M)*(t+1)*(8*exp (-(m:ℝ)/T))
    rw [←mul_assoc]
    exact mul_le_mul (by nlinarith) head (exp_nonneg _) (by positivity)
  · refine (mul_le_mul_of_nonneg_left bound (by positivity:
      0≤64*(1+21*M)*exp 1*(t+1)^3)).trans ?_
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (exp_nonneg _)
    linarith only [show 0≤(1+21*M)*exp 1*(t+1)^3 by positivity]

def tripleConstant (M b:ℝ):=9*(1+21*M)*planeEnvelopeConstant (8*(1+M)) b

theorem triple_bound {n p m:ℕ} [NeZero n] [NeZero p] {M b:ℝ} (mn:0≤M) (bn:0≤b)
    (hn:4≤n) (hm:n-2≤m) (ru:rate n p≤1):
    (p:ℝ)*space3Price M m (lowerEnvelope p b) ≤ tripleConstant M b*logSize n p^2:=by
  let D:=logSize n p
  let t:=lowerEnvelope p b
  have tpos:0<t:=(envelope_mills_budget p bn).1
  have dp:1≤D:=logSize_ge_one n p
  have dn:0≤D:=zero_le_one.trans dp
  have logle:log (p:ℝ)≤D:=by dsimp [D,logSize];linarith only [Real.log_natCast_nonneg n]
  have t2:t^2≤2*D:=by
    dsimp only [t,lowerEnvelope];rw [sq_sqrt (zero_le_one.trans (le_max_left ..))]
    apply max_le (by linarith only [dp]);linarith only [logle,bn,Real.log_nonneg (show 1≤1+log (p:ℝ) by linarith only [Real.log_natCast_nonneg p])]
  have tlim:t≤2*sqrt D:=by
    apply (sq_le_sq₀ tpos.le (show 0≤2*sqrt D by positivity)).mp;rw [mul_pow,sq_sqrt dn];linarith only [t2,dn]
  have d1:1≤sqrt D:=by simpa only [sqrt_one] using sqrt_le_sqrt dp
  have ub:1+t≤3*sqrt D:=by linarith only [tlim,d1]

  haveI : NeZero m:=⟨by omega⟩
  have q:=mul_le_mul_of_nonneg_left (triple_plane mn tpos m) (Nat.cast_nonneg p)
  rw [mul_left_comm (p:ℝ)] at q
  have e:=plane_envelope_sum (M:=8*(1+M)) (by positivity) bn hn hm ru
  have le:t+1≤3*√D:=by linarith only [ub]
  have p0:0 ≤ (p:ℝ)*planeTailPrice (8*(1+M)) m t:=by unfold planeTailPrice;positivity
  refine q.trans ((mul_le_mul (mul_le_mul_of_nonneg_left le (by positivity)) e p0 (by positivity)).trans_eq ?_)
  change 3*(1+21*M)*(3*√D)*(planeEnvelopeConstant (8*(1+M)) b*D*√D) = tripleConstant M b * D^2
  unfold tripleConstant
  linear_combination 9*(1+21*M)*planeEnvelopeConstant (8*(1+M)) b*D*(sq_sqrt dn)
end Drop

end OrdinaryWildThreeHalves.EvenFit.One
