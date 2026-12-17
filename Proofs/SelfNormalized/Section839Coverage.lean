import SelfNormalized.Section839Choose
import SelfNormalized.Section839Endpoints
import SelfNormalized.Section839TailCalibrated
import SelfNormalized.Section839IntPopLevel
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

open Response (slopeCost log_mono rootCost windowCost normCost bendCost stretch
    largeCost tolerance)
open Base
set_option maxHeartbeats 13000000

def batch (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (ν:ProbabilityMeasure ℝ)
    (n:ℕ) (s f B M κ K η c L U H δ:ℝ):Prop:=
  let D:=logSize n p
  let R:=D^3/n
  let W:=responseWeights n P F s (logSize 1 p)
  let l:=s-1/√(logSize 1 p)
  let ω:=jointWeights F l L U W
  let b:=bill (m:=n) R H (D^3/(n:ℝ)^2) ω
  let X:=heightCap B M κ K η c
  ∀x∉originalBad M D, R≤b x → b x<δ → 16*b x≤1 → c*X*√(b x)≤1/2 → Cov P x x D B M →
    Trials P F ν x s f B M L U (X*√(b x)) (b x)

def movedError [NeZero p] (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (ν:ProbabilityMeasure ℝ)
    (n:ℕ) (s f r:ℝ) (rn:0<r) (sz:mass (linearArray n P F s f⁻¹)≤√r):ℝ:=
  let W:=fittedWeights n P F s f⁻¹ r rn sz
  let g:=responseScale n P F s r*r/f
  let Y:=Strip.rowScore P W (fourth ν) (√(r/(n:ℝ)))
  let Z:=fun x:Rows n p=>maximum .upper x+g*empirical Y x
  |(Base.sample P n).real {x|Z x≤s}-movedLevel n P F s g Y|

theorem combine {x y z a t e v C E A T:ℝ} (u:x≤y+z+e+|v-a|)
    (band:e≤E*R) (cost:y+z+E*R≤C*R) (mv:|t-a|≤A*T) (dn:0≤T) (dr:T≤R):
    x≤(C+|A|) *R+|v-t|:=by
  have m:=mv.trans (mul_le_mul (le_abs_self _) dr dn (abs_nonneg _))
  linarith only [u,band,cost,m,abs_sub_le v t a]

/-- Only two distributional estimates remain. All constants precede the
sample size, dimension, laws and quantile level in the quantifiers. -/
theorem double_coverage {u ρ:ℝ} (mn:0≤M) (kn:0<κ) (kp:0<K) (ep:0<η) (eu:η<1/2)
    (bt:1≤B) (gu:0<u) (gr:0≤ρ) (ru:ρ<1):
    ∃ c:ℝ,0<c ∧ ∀L U:ℝ,1≤L → jointCoef M B<L → envCap B M κ K η c≤U →
    ∃H δ C:ℝ, 0<H ∧ 0<δ ∧ 0<C ∧
    ∀ (k m p:ℕ) [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
      (P:ProbabilityMeasure (Vec p)) (ν:ProbabilityMeasure ℝ)
      (F:Matrix (Fin p) (Fin p) ℝ) (a:ℝ),
    dataClass P M κ K → boundedWeights ν B → (∫ z,z^3 ∂(ν:Measure ℝ))=1 →
    (∀i j,(∑t,F i t*F j t)=correl P i j) → Strip.projectedGap P 1 u ρ →
    2*η≤a → a≤1-2*η → k+m≤3*k → k+m≤3*m →
    let n:=k+m
    let D:=logSize n p
    let R:=D^3/n
    R≤1 → R≤tolerance (rootCost M κ K η c) η →
    ∃s f, Calibrated n P F M κ K η c a s f ∧
    let r:=stretch κ K η c ^2 * logSize 1 p
    ∃ (rn:0<r) (sz:mass (linearArray n P F s f⁻¹)≤√r),
    batch P F ν n s f B M κ K η c L (2*U) H δ →
    |(sample P n).real {x|wildDouble ν .upper x (2*η) a}-a| ≤
      C*R+movedError P F ν n s f r rn sz:=by
  obtain ⟨c,cp,cal⟩:=Response.gaussian_calibration mn kn kp ep eu
  refine ⟨c,cp,?_⟩
  intro L U lb cl ue
  obtain ⟨H,V,Z₀,hp,vn,zp,cov⟩:=coverage_reduction (κ:=κ) mn kp ep (by linarith)
    zero_le_one lb bt cl
  let X:=heightCap B M κ K η c
  let q:=bendCost κ K η c X
  let Q:=recenterPrice K η 1 L (2*U) V (q+normCost κ K η*translationCost B)
  have un:0≤2*U:=Response.wpos.trans (wfull (amp_nn kn η) (zero_le_one.trans (coPos ..)) ue)
  have qn:0≤q:=mul_nonneg (Response.jnn ..) (sq_nonneg _)
  obtain ⟨δ,dp,ds,limit⟩:=select_limit ep lb c X Q
  let D₀:=Z₀+(1+(paddedCost K η 1 L (2*U)+6)*colConst H 0 M)/δ
  let E:=Strip.calibratedBandCost M κ K η c B L (2*U) H Q u ρ
  let Y₀:=(6*M+M)*stretch κ K η c^4+D₀+E
  let A₀:=Response.covCost M κ K η c B
  refine ⟨H,δ,1+|Y₀|+|A₀|,hp,dp,by positivity,?_⟩
  intro k m p _ _ _ _ P ν F a law wt match3 fac gap lo hi bal₁ bal₂ n D R one sm
  obtain ⟨s,f,w⟩:=cal n p P F a law fac lo hi sm
  obtain ⟨fp,rp,rd,rp₁,rd₁,do₁,sl,sz,szS,_,aa,gb⟩:=w.normalizations
  refine ⟨s,f,w,rp₁,sz,?_⟩
  intro tests
  let A:=slopeCap κ K η c
  let B₀:=largeCost κ K η c
  let L₀:=1+Response.factor η
  let r₀:=logSize 1 p
  let r₁:=stretch κ K η c ^ 2 * r₀
  let D₁:=stretch κ K η c ^ 2 * D
  let l:=s-1/√r₀
  let S:=responseScale n P F s r₀
  let charge:=recenterPrice K η 1 L (2*U) V (q+S*translationCost B)
  have pos:=Response.norm_positive kn K η
  have ap:0<A:=pow_pos (mul_pos cp pos) _
  have bn:0≤B₀:=mul_nonneg (mul_pos cp pos).le (zero_le_one.trans (Response.radius_one kn cp.le))
  have ln:0≤L₀:=add_nonneg zero_le_one (zero_le_one.trans (Response.fac_one _))
  have ls:l≤s:=sub_le_self _ (by positivity)
  have eq:s-l=1/√r₀:=sub_sub_cancel _ _
  have rr:0≤R:=div_nonneg (pow_nonneg (zero_le_one.trans (logSize_ge_one n p)) _) (Nat.cast_nonneg _)
  obtain ⟨ch,cc⟩:=charge_bounds (zero_le_one.trans lb) vn qn B K η (2*U)
    (responseScale_pos n P F s r₀).le szS
  have ans:=cov k m p P ν F (2*η) a s f l r₀ r₁ D₁ (2*U) (1+|s|) q A B₀ L₀ δ law wt match3 fac
    w.cen.lower w.cen.upper eq.le ls un qn (by positivity) fp ap bn ln dp ds
    one do₁ sl w.level rp rd rp₁ rd₁ sz aa gb
  have band:=Strip.calibrated_band w mn kn kp ep (by linarith) (zero_le_one.trans lb) un hp.le
    (fourth_cap wt) ch.le cc gap gu gr ru bal₁ bal₂ one rp₁ sz
  have anchor:=w.moved_anchor mn wt rp₁ sz
  have dd:=logSize_ge_one n p
  have dn:0≤D^2/n:=by positivity
  have dr:D^2/n≤R:=div_le_div_of_nonneg_right (pow_le_pow_right₀ dd (by decide)) (Nat.cast_nonneg _)
  have pay:=cover_budget (n:=n) (p:=p) mn (stretch κ K η c) D₀ E
  have big:Y₀*R≤(1+|Y₀|)*R:=mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)) rr
  refine combine (ans ?_) band (pay.trans big) anchor dn dr
  intro x ok rb bd co
  obtain ⟨tiny,ce,sh,ss⟩:=limit _ (rr.trans rb) bd
  have ce':=le_trans (mul_le_mul_of_nonneg_right cc (sqrt_nonneg _)) ce
  exact endpoints w mn lo hi wt bt hp.le lb ue ch ce' tiny one sh ss ok rb le_rfl co
    (tests x ok rb bd tiny ss co)
#print axioms double_coverage
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
