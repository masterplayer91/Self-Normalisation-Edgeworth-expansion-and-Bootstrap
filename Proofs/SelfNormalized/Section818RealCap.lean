import SelfNormalized.Section818RealTotal
import SelfNormalized.Section818RealFee
import SelfNormalized.Section818MidGram
import SelfNormalized.Section818LargeDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H:ℝ}

def realCost (B L Q c:ℝ) :=
   144*L^2 * centerLoss Q c + rowPrice B * (64*L^3*Q) +
      (B+B^2*(2*L*c)) * (2*L*c)

theorem cost_pos (bn:0≤B) (ln:0≤L) (qn:0≤Q) (cn:0≤c) :
    1 ≤ exp (realCost B L Q c) :=by
  have v:=rowPrice_nonneg bn
  rw [one_le_exp_iff]
  unfold realCost centerLoss;positivity

theorem center_cost (θ:Vec k) (kp:1≤(k:ℝ)) (dp:0<D) (qn:0≤Q)
    (hn:1≤L*√D) (ts:|t|≤L*√D) (e:energy θ≤k*(L*√D)^2):
    tangentRadius (contour θ 0) t ^ 2*(centerLoss Q c/(k*D)) ≤
      (144*L^2*centerLoss Q c)*k:=by
  have pk:0<(k:ℝ):=zero_lt_one.trans_le kp
  have h:=fit_radius θ 0 t hn e ts
  have h0:energy (0:Vec k)=0:=by simp [energy]
  rw [h0,add_zero,mul_one] at h
  have z:=h.trans (mul_le_mul_of_nonneg_right
    (show 6*(1+(k:ℝ))≤12*k by linarith only [kp]) (zero_le_one.trans hn))
  have b:0≤centerLoss Q c:=by unfold centerLoss;positivity
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (rad_pos ..) z 2)
    (by positivity:0≤centerLoss Q c/(k*D))).trans_eq ?_
  rw [mul_pow (12*(k:ℝ)),mul_pow L,sq_sqrt dp.le]
  field_simp
  ring

theorem core_condition [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (wgt:weightClass ν B) (bn:0≤B)
    (data:dataClass P M κ U) {x:Rows n p} (g:GoodMid P c Q x) (cp:0<c) (qn:0≤Q)
    (J:Fin k→Fin p) (ret:∀j,x∉omittedColumn c (J j))
    (kp:1≤k) (ku:k≤truncOrder (rate n p)) (ru:rate n p≤1)
    (hn:1≤L*√(logSize n p)) (ts:|t|≤L*√(logSize n p)):
    RealCap ν P J x t (L*√(logSize n p)) (exp (realCost B L Q c)):=by
  intro θ e
  let D:=logSize n p
  let m:ℝ:=truncOrder (rate n p)
  let mid:=c*√n/(m*√D)
  let hi:=c*√n/√D
  let y:=middleRows mid x
  have pk:1≤(k:ℝ):=by exact_mod_cast kp
  have kp':0<(k:ℝ):=zero_lt_one.trans_le pk
  have mk:(k:ℝ)≤m:=by unfold m;exact_mod_cast ku
  have dp:0<D:=zero_lt_one.trans_le (logSize_ge_one n p)
  have pn:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have hp:0≤hi:=by unfold hi;positivity
  have hh:0≤L*√D:=zero_le_one.trans hn
  have ln:0≤L:=nonneg_of_mul_nonneg_left hh (sqrt_pos.mpr dp)
  have cap j:=mid_compare (x:=x) J hp (lo:=c*√n/(m*D)) (mid:=mid)
    (z:=1/(m*D)) ret j
  have f:moveFee B θ t J x y ≤ (B+B^2*(2*L*c)) * (2*L*c)*k:=by
    refine (fee_total θ t J x y (by positivity:0≤2*hi/√n) cap bn hh ts e).trans_eq ?_
    unfold hi;field_simp
    ring
  have a j:(∑i,|y i (J j)/√n|^3)≤Q/((k:ℝ)^2*(√D)^3):=by
    exact (g.2.1 _ (ret j)).trans (div_le_div_of_nonneg_left qn (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ kp'.le mk 2) (by positivity)))
  have b:cubeRad θ t J y ≤ (64*L^3*Q)*k:=by
    refine (cube_total θ J y pk hh e ts a).trans_eq ?_
    field_simp
    ring
  have cc:=center_cost (c:=c) θ pk dp qn hn ts e
  have gp:0≤centerLoss Q c/(k*D):=by unfold centerLoss;positivity
  refine (tilted_mgf wgt bn θ t J x y (pop J P) (pop_diag data J) gp
    (mid_gram g cp qn J ret kp ku ru)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (exp_nonneg _)
  rw [←exp_nat_mul,exp_le_exp]
  unfold realCost
  linarith only [cc,mul_le_mul_of_nonneg_left b (rowPrice_nonneg bn),f]

end OrdinaryWildThreeHalves.EvenFit
