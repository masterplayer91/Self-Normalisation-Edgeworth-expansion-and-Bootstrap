import SelfNormalized.Section822RankSignedLarge
import SelfNormalized.Section822RankSignedScatter

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}


open Section811.Bridge

theorem signed_expansion [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (mh : 20 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    {Y:ℝ} (sn : 0≤s) (sy:|s|≤Y) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)
    {Q:ℝ} (qp:0<Q) (g:GoodMid P b Q x) (bp:0<b) (bu:b≤1)
    (tn:|t|≤n) (all:keepColumns b x=Finset.univ) (mp:p<truncOrder (rate n p)):
    |leftFit ν x t - fullCDF P A x t| ≤
      envelopeCost n P A s ((2*scatterZ Q L b B c)*grow κ U Y) (transferZ B κ U L Q b c*grow κ U Y)
      (6*(B+1)*L) (cubicBase κ * fitNoiseConst (fitDecay c κ) κ * exp 1) x :=by
  have ln:0≤L:=nonneg_of_mul_nonneg_left (zero_le_one.trans hH)
    (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))

  have near: |min 0 |t|-0| *(1+|(0:ℝ)|)≤1:=by simp [min_eq_left (abs_nonneg t)]
  have a:=nonlinear_signed data fac wgt gap cp bn bp bu qp ln zero_le_one g ru
    (le_refl 0) all near sh
  rw [one_mul] at a
  have r:=signed_large_full data wgt bn match3 kp up cp gap A fac x ap mh good ru small₁ small₂
    sn sy hH sh eH qp.le g bp bu tn
  have zn:0≤scatterZ Q L b B c:=by
    have h:=Scatter.scalarPrice_nn Q L
    have f:=Scatter.pen_nonneg (Scatter.colBound Q b) B L cp
    unfold scatterZ;positivity
  have u:=a.trans (lift_zero_window data kp up A fac sn sy zn x)
  have e:=finite_tangent ν P A b x t mp
  have eq:affineCDF P A b x t=fullCDF P A x t:=by
    unfold affineCDF fullCDF
    congr 1;funext J
    simp [affineTerm,fullTerm,all]
  rw [eq] at e
  refine (abs_sub_le ..).trans ((add_le_add u (e.trans r)).trans ?_)
  unfold envelopeCost transferZ
  rw [←add_assoc]
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  have w0:0≤boundZ L (fitDecay c κ) κ U (exp (realCost B L Q b))*grow κ U Y:=
    mul_nonneg (zero_le_one.trans (boundZ_pos (cost_pos bn ln qp.le bp.le))) (grow_positive ..).le
  exact le_mul_of_one_le_left (sum_nonneg (fun _ _=>mul_nonneg (weight_nn w0 ..) (width_nn ..)))
    (by norm_num)

end OrdinaryWildThreeHalves.EvenFit.One
