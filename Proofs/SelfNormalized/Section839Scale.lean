import SelfNormalized.Section839Columns
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open EvenFit.One.Trilinear (cubicResponse tensor skew_identity)
open WildOrthantGeometry (orthant)
open Response (Central Window Calibrated)
set_option maxHeartbeats 3000000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η β A C f l α R : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {ν : ProbabilityMeasure ℝ}
variable {ω d : Fin p → ℝ}

open Response (rootCost log_mono slopeCost windowCost upperCost upper_pos mark_margin secant_margin bendCost)
theorem center_gap [NeZero n] [NeZero p] (w:Calibrated n P F M κ K η c a s f)
    (mn:0≤M) (rb:logSize n p^3/n≤b):
    |a-gaussianMaxCDF F s|≤|rootCost M κ K η c| *√b:=by
  have u:=w.cen.level_rate w.cp w.lower mn n
  rw [w.level] at u
  have nn:0≤logSize 1 p:=zero_le_one.trans (logSize_ge_one _ _)
  have h:((√(logSize 1 p))^3/√(n:ℝ))^2 ≤ logSize n p^3/n:=by
    rw [div_pow,←pow_mul,mul_comm (3:ℕ),pow_mul,sq_sqrt nn,sq_sqrt (Nat.cast_nonneg _)]
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ nn (log_mono n p) _) (Nat.cast_nonneg _)
  exact u.trans (mul_le_mul (le_abs_self _) (le_sqrt_of_sq_le (h.trans rb)) (by positivity) (abs_nonneg _))

def size (A C Q:ℝ) := |Q| + 2*(|A|+2*|C|+7)
theorem size_ge {Q:ℝ} (A C:ℝ): Q ≤ size A C Q:=by
  exact (le_abs_self Q).trans (le_add_of_nonneg_right (by positivity))
theorem size_nn (A C Q:ℝ):0≤size A C Q:=by unfold size;positivity

theorem automatic_scale {G g T E Q:ℝ} (ep:0<η) (lo:2*η≤a) (hi:a≤1-2*η)
    (fp:0<f) (bp:0<b) (en:0<E)
    (tiny:E*√b≤1) (shrink:size A C Q*√b≤η)
    (ga:|a-G|≤|A| *√b) (gc:|g|≤C*√b) (both:|g+T|≤C*√b):
    Scale (2*η) a f (G+g) T (E*b) (size A C Q*√b):=by
  have ee:E*b≤√b:=by
    have v:=mul_le_mul_of_nonneg_right tiny (sqrt_nonneg b)
    rw [mul_assoc,←sq,sq_sqrt bp.le,one_mul] at v
    exact v
  have tg:=abs_le.mp (gc.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg b)))
  have tb:=abs_le.mp (both.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sqrt_nonneg b)))
  have ta:=abs_le.mp ga
  have nn:=mul_nonneg (abs_nonneg Q) (sqrt_nonneg b)
  have nn':=mul_nonneg (abs_nonneg A) (sqrt_nonneg b)
  have nn'':=mul_nonneg (abs_nonneg C) (sqrt_nonneg b)
  refine ⟨by positivity,by positivity,fp,?_,?_,?_⟩
  · unfold size at shrink; linarith only [lo,tg.1,tb.2,ee,nn,nn',nn'',sqrt_nonneg b,shrink]
  · unfold size at shrink; linarith only [hi,tg.2,tb.1,ee,nn,nn',nn'',sqrt_nonneg b,shrink]
  · rw [←le_sub_iff_add_le,abs_le];unfold size
    constructor<;>linarith only [ta.1,ta.2,tb.1,tb.2,ee,nn,nn'']

theorem calibrated_window [NeZero n] [NeZero p] (w:Calibrated n P F M κ K η c a s f)
    (B:ℝ) (ap:0≤A) (bn:0≤b) (hn:0≤H) (sw:windowCost κ K η B A≤H)
    (small:c*H*√b≤1/2):
    let D:=logSize n p
    let r:=logSize 1 p
    let h:=H*√b
    let l:=s-1/√r
    0≤h ∧ 3*h≤2*f*(s-l) ∧
    |s|+h/f ≤ 1+|s| ∧ f*(6*√(markCharge B A*b/D))≤h/2 ∧
    ∀j:ℝ, |j|≤h →
      l≤s+j/f ∧ |gaussianMaxCDF F (s+j/f)-gaussianMaxCDF F s-j| ≤
        bendCost κ K η c H*b:=by
  intro D r h l
  have u:=upper_pos κ K η
  have lp:=sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one 1 p))
  have lo:1≤√r:=by simpa [r] using sqrt_le_sqrt (logSize_ge_one 1 p)
  have mo:=secant_margin (s:=s) w.cp lp w.lower small
  have dd:s-l=1/√r:=sub_sub_cancel _ _
  have hh:0≤h:=by unfold h;positivity
  have le:h/f≤1/√r:=by
    rw [div_le_iff₀ w.fp,mul_comm (1/√r)]
    change 3*h≤2*f*(s-l) at mo
    rw [dd] at mo
    linarith only [mo,hh]
  refine ⟨hh,mo,?_,?_,?_⟩
  · have t:=le.trans (one_div_le_one_div_of_le zero_lt_one lo)
    linarith only [t]
  · have hi:=w.upper.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (log_mono n p)) u.le)
    refine le_trans (b:=windowCost κ K η B A*√b/2) ?_
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right sw (sqrt_nonneg _)) (by norm_num))
    exact mark_margin u.le (by unfold markCharge;positivity) bn w.fp hi
      (zero_lt_one.trans_le (logSize_ge_one n p)) rfl
  · intro j jh
    have lj:=div_le_div_of_nonneg_right (abs_le.mp jh).1 w.fp.le
    rw [neg_div] at lj
    refine ⟨by linarith only [le,lj,dd],?_⟩
    have xx:=w.lower
    rw [w.feq] at xx ⊢
    exact w.cen.bend w.cp xx bn (small.trans (by norm_num)) jh
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
