import SelfNormalized.Section838Discount
import SelfNormalized.Section838Coverage
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open Response (Calibrated Central)
open Section811
set_option maxHeartbeats 2200000
variable {n p:ℕ} {P:ProbabilityMeasure (Vec p)} {F:Matrix (Fin p) (Fin p) ℝ}
variable {M κ K η B c X L a s f b D t C d q h v:ℝ}


/-- Inverting the Gaussian tail bound recovers the logarithmic scale
from the magnitude of any central cutoff, including negative values. -/
def slopeRadius (K η:ℝ) := √(1+|exp (((2:ℝ)^K-1)*(-log η))/normalTailConstant|)

theorem central_radius [NeZero p] (w:Central P F M κ K η (Response.height η p) s) :
    √(logSize 1 p) ≤ slopeRadius K η*(1+|s|) := by
  let A:=exp (((2:ℝ)^K-1)*(-log η))/normalTailConstant
  have b:(p:ℝ)*exp (-(s^2)/2)≤A*(1+|s|):=
    central_exponential_price P F w.law w.fac w.up w.ep w.lower
  have pp:0<(p:ℝ):=Nat.cast_pos.mpr (NeZero.pos p)
  have r:= (Real.log_le_sub_one_of_pos (mul_pos pp (exp_pos (-(s^2)/2)))).trans
    (sub_le_sub b (le_refl 1))
  rw [log_mul pp.ne' (exp_pos _).ne',log_exp] at r
  have u:1+|s|≤(1+|s|)^2:=by nlinarith [abs_nonneg s]
  have cost := mul_le_mul (le_abs_self A) u (by positivity) (abs_nonneg _)
  have top:s^2/2≤(1+|s|)^2:=by nlinarith [sq_abs s,abs_nonneg s,sq_nonneg s]
  apply (sqrt_le_iff).mpr
  refine ⟨by unfold slopeRadius; positivity,?_⟩
  change logSize 1 p≤(√(1+|A|)*(1+|s|))^2
  rw [mul_pow,sq_sqrt (by positivity)]
  unfold logSize
  rw [Nat.cast_one,log_one]
  linarith only [r,cost,top]

theorem elementary_width
    (do':1≤D) (tn:0≤t) (ts:t≤a*D) (an:0≤a)
    (bn:0≤b) (bd:b≤d) (vn:0≤v) (vd:v≤d)
    (xn:0≤X) (cp:0<c) (fp:0<f) (fc:1≤f*c) (C:ℝ) :
    |(t^2*(C*v))/D^2+(X*√b/2/f)^2+b| ≤
      (a^2*|C|+(X*c)^2+1)*d := by
  have dp:=zero_lt_one.trans_le do'
  have dn:=bn.trans bd
  have first : |t^2*(C*v)/D^2| ≤ a^2*|C| *d := by
    rw [abs_div,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg t),
        abs_of_nonneg vn,abs_of_nonneg (sq_nonneg D)]
    refine (div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ tn ts 2) (mul_le_mul_of_nonneg_left vd (abs_nonneg C))
        (by positivity) (by positivity)) (sq_nonneg D)).trans_eq ?_
    field_simp <;> ring
  have top:X*√b/2/f ≤ X*c*√d := by
    apply (div_le_iff₀ fp).mpr
    have root:=mul_le_mul_of_nonneg_left (sqrt_le_sqrt bd) xn
    have hi:=mul_le_mul_of_nonneg_left fc (show 0≤X*√d by positivity)
    linarith only [root,hi,show 0≤X*√b by positivity]
  have snd:=pow_le_pow_left₀ (show 0≤X*√b/2/f by positivity) top 2
  rw [mul_pow (X*c),sq_sqrt dn] at snd
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add first (le_trans (abs_of_nonneg (sq_nonneg _)).le snd))) ((abs_of_nonneg bn).le.trans bd)).trans_eq ?_)
  · ring

#print axioms central_radius
#print axioms elementary_width



def widthBudget (M _κ K η B c X:ℝ) := 1 + slopeRadius K η*
  ((1+Response.factor η)^2*|jointCoef M B|+(X*c)^2+1)

theorem widthBudget_one (M κ K η B c X:ℝ) :
    1 ≤ widthBudget M κ K η B c X := by
  unfold widthBudget slopeRadius
  exact le_add_of_nonneg_right (by positivity)

theorem width_offsets (qp:0<q) (fp:0<f) (ft:q/c≤f) (cp:0<c)
    (cn:1≤C) (est:q*|t|≤C*d) (dl:d≤1/L) (cl:4*C≤L)
    (cb:c*X*√b≤1/2) (s:ℝ) :
    ∀ j:ℝ, |j|≤X*√b → |t|≤1/(2*q) ∧
      (∀v:ℝ,|v|≤|t| → s-1/q≤s+j/f+v ∧ s+j/f+v≤s+1/q):=by
  intro j hj
  have cc:=zero_lt_one.trans_le cn
  have lp:0<L:=by linarith
  have ce:C*d≤1/2:=by
    have a:=mul_le_mul_of_nonneg_left dl cc.le
    rw [←mul_div_assoc,mul_one] at a
    exact a.trans ((div_le_iff₀ lp).mpr (by linarith))
  have sl:|t|≤1/(2*q):=by
    apply (le_div_iff₀' (by positivity)).mpr
    linarith only [est,ce]
  have js:|j/f|≤1/(2*q):=by
    rw [abs_div,abs_of_pos fp,div_le_div_iff₀ fp (by positivity),one_mul]
    apply le_trans _ ft
    apply (le_div_iff₀ cp).mpr
    have aa:=mul_le_mul_of_nonneg_right hj (show 0≤2*q*c by positivity)
    linarith only [aa,mul_le_mul_of_nonneg_right cb qp.le]
  refine ⟨sl,?_⟩
  intro v hv
  have a:=abs_le.mp js
  have b:=abs_le.mp (hv.trans sl)
  have e:1/q=2*(1/(2*q)):=by ring
  rw [e]
  constructor <;> linarith only [a.1,a.2,b.1,b.2]

variable [NeZero n] [NeZero p]
/-- The fee of one coordinate controls its physical half-width at the
Gaussian central scale. All offsets and both endpoint signs fit into
the same central neighborhood when the coordinate is retained. -/
theorem width_geometry (w:Calibrated n P F M κ K η c a s f)
    (xn:0≤X) (rb:logSize n p^3/n ≤ b) (x:Rows n p) (i:Fin p) :
    let D:=logSize n p
    let r:=logSize 1 p
    let z:=halfWidth D (jointCoef M B) (1+|s|) (X*√b) f b x i
    let d:=feeCol (D^3/(n:ℝ)^2) b x i
    let C:=widthBudget M κ K η B c X
    √r*|z|≤C*d ∧ (d≤1/L → 4*C≤L → c*X*√b≤1/2 →
      ∀j:ℝ,|j|≤X*√b → |z|≤1/(2*√r) ∧
        (∀v:ℝ, |v|≤|z| → s-1/√r≤s+j/f+v ∧ s+j/f+v≤s+1/√r)) := by
  intro D r z d C
  obtain ⟨fp,rp,rd,_,_,_,_,_,_,_,_,_⟩:=w.normalizations
  have cp:=w.cp
  have r1:1≤√r:=by simpa only [sqrt_one] using sqrt_le_sqrt (logSize_ge_one 1 p)
  have dd:1≤D:=logSize_ge_one n p
  have dp:=zero_lt_one.trans_le dd
  have an:=zero_le_one.trans (Response.fac_one η)
  have ts:1+|s|≤(1+Response.factor η)*D:=by
    rw [add_mul,one_mul]
    have e:√r≤D:=(sqrt_le_sqrt rd).trans ((sqrt_le_iff).mpr ⟨dp.le,by nlinarith⟩)
    exact add_le_add dd (w.cen.sq.trans (mul_le_mul_of_nonneg_left e an))
  have bn:0≤b:=by exact le_trans (by have:=zero_lt_one.trans_le (logSize_ge_one n p);positivity) rb
  have rw0:0≤rowFourth x i:=Finset.sum_nonneg fun _ _=>by positivity
  have bd:b≤d:=le_add_of_nonneg_left (by positivity)
  have dn:=bn.trans bd
  have vn:0≤colRisk D x i:=by unfold colRisk;positivity
  have vd:colRisk D x i≤d:=by
    change D^3/n≤b at rb
    unfold colRisk d feeCol
    linarith only [rb]
  have fc:1≤f*c:=r1.trans ((div_le_iff₀ cp).mp w.lower)
  have e:=elementary_width dd (by positivity) ts (by positivity) bn bd vn vd xn cp fp fc (jointCoef M B)
  have est:√r*|z|≤C*d:=by
    have cap:=central_radius w.cen
    have sc:√r/(1+|s|)≤slopeRadius K η:=(div_le_iff₀ (by positivity)).mpr cap
    unfold z halfWidth
    rw [abs_div,abs_of_pos (show 0<1+|s| by positivity),←mul_div_assoc,mul_div_right_comm]
    refine (mul_le_mul sc e (abs_nonneg _) (sqrt_nonneg _)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) dn
  refine ⟨est,?_⟩
  intro dl cl cb
  exact width_offsets (sqrt_pos.mpr rp) fp w.lower cp (widthBudget_one ..) est dl cl cb s

#print axioms width_geometry
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
