import SelfNormalized.Section819OneTransfer
import SelfNormalized.Section820Columns
import SelfNormalized.Section820ProxyScatter
import SelfNormalized.Section820ProxyFull
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open SelfNormalized.WildCube (curve)
open Section811.Bridge

theorem paired_expansion [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} {y:Rows n p} (agree:agrees b x y) (ap : 0 < C) (mh : 20 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (sn : 0≤s) (st : s ≤ t) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)
    {Q:ℝ} (qp:0<Q) (g:GoodMid P b Q x) (bp:0<b) (bu:b≤1)
    (tn:|t|≤n) {η:ℝ} (ep:0<η) (central:curve A s∈Icc η (1-η)) (tp:0<t):
    |leftFit ν (screen b x) t - affineCDF P A b x t| ≤
      envelopeCost n P A s (scatterZ Q L b B c) (transferZ B κ U L Q b c)
      (6*(B+1)*L) (tailZ B κ U L Q b c η) y :=by
  have ln:0≤L:=nonneg_of_mul_nonneg_left (zero_le_one.trans hH)
    (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))
  have near: |min s t-s| *(1+|s|)≤1:=by simp [min_eq_left st]
  have a:=paired_nonlinear data fac wgt gap cp bn bp bu qp ln zero_le_one agree g ru sn tp near
    ((le_abs_self t).trans sh)
  rw [one_mul] at a
  have r:=paired_large data wgt bn match3 kp up cp gap A fac x y agree ap mh good ru small₁ small₂
    sn st hH sh eH qp.le g bp bu tn
  have e:=tangent_bound data wgt bn kp up cp gap A fac x ap mh good ru small₁ small₂
    near hH sh eH (cost_pos bn ln qp.le bp.le) (all_directions wgt bn data g bp qp.le ru hH sh)
    ep central tp
  refine (abs_sub_le _ _ _).trans ((add_le_add a (e.trans (add_le_add
    (mul_le_mul_of_nonneg_left r (by norm_num)) le_rfl))).trans_eq ?_)
  unfold envelopeCost scatterZ transferZ tailZ; ring

end OrdinaryWildThreeHalves.EvenFit.One
