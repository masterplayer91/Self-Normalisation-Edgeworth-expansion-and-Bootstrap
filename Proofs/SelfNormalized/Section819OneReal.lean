import SelfNormalized.Section819OneAggregate
import SelfNormalized.Section819CubicRaw
import SelfNormalized.Section818RealWindow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

variable {t D Q L H:ℝ}
theorem wave_mid [NeZero n] (wgt:weightClass ν B) (bn:0≤B) (θ:Vec k) (t:ℝ)
    (J:Fin k→Fin p) (x y:Rows n p) :
    ‖oneWave ν (contour θ 0) t J x‖ ≤ exp (
      (quad (contour θ 0) t (raw J y)-quad (contour θ 0) t (outer (av J y))).re+
      rowPrice B*cubeRad θ t J y+moveFee B θ t J x y):=by
  let a:=contour θ 0
  let z:=zRow a J x
  let d:=dRow a t J x
  let u:=zRow a J y
  let v:=dRow a t J y
  have hz i:(u i).im=0:=by simp [u,zRow,linearWave,a,contour,waveArgument,Complex.im_sum]
  have hd i:(v i).im=0:=by
    simp [v,a,dRow,quadraticWave,contour,waveArgument,Complex.im_sum,
      Complex.mul_im,←Complex.ofReal_pow,Complex.div_ofNat_im]
  let T i:=(core (u i) (v i)).re+rowPrice B*radius (u i) (v i)^3+
    entryFee B (z i) (d i) (u i) (v i)
  have ch i:=row_two (z:=z i) (d:=d i) wgt bn (hz i) (hd i)
  have h:‖oneWave ν (contour θ 0) t J x‖≤∏i,exp (T i):=by
    rw [oneWave,norm_prod];exact prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>(ch i).1)
  refine h.trans_eq ?_
  rw [←exp_sum]
  simp only [T,sum_add_distrib,←mul_sum,←Complex.re_sum,u,v,z,d,sum_core,a,cubeRad,moveFee]

theorem tilted_mgf [NeZero n] (wgt:weightClass ν B) (bn:0≤B) (θ:Vec k) (t:ℝ)
    (J:Fin k→Fin p) (x y:Rows n p) (R:Table k) (diag:∀i,R i i=1)
    {d:ℝ} (dn:0≤d) (bd:∀i j,|(raw J y-outer (av J y)-R) i j|≤d):
    ‖tangentCF ν (contour θ 0) t J x‖ ≤ exp (bil R θ θ/2) *
      exp (tangentRadius (contour θ 0) t ^2*d +rowPrice B*cubeRad θ t J y+moveFee B θ t J x y):=by
  let a:=contour θ 0
  have q:=(Complex.re_le_norm _).trans (quad_limit a t _ dn bd)
  rw [qsub,qsub] at q
  rw [tangent_eq,norm_mul,←fit_gaussian_real θ t R diag,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (wave_mid wgt bn θ t J x y).trans ?_
  rw [Complex.norm_exp,←exp_add,exp_le_exp]
  rw [Complex.sub_re] at q
  unfold a at q
  linarith only [q]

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


end OrdinaryWildThreeHalves.EvenFit.One
