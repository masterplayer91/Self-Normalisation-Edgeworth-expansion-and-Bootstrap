import SelfNormalized.Section819OneFull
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

/-- Restoration of all deleted columns, using the upper event including ties. -/
theorem restore [NeZero p] (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) {s t:ℝ} (tp:0<t) (st:s≤t) :
    |leftFit ν x t-leftFit ν (screen b x) t| ≤ missed ν b s x :=by
  let E:=fittedOmitted (n:=n) (p:=p) b (fun _=>s) (fun _=>s)
  let F:Set (Vec n):={w | OrdinaryWildThreeHalves.score (resample x w)<t}
  let R:Set (Vec n):={w | OrdinaryWildThreeHalves.score (resample (screen b x) w)<t}
  have fm:MeasurableSet F:=by
    unfold F;apply measurableSet_lt _ measurable_const
    exact score_measurable.comp (by unfold resample;fun_prop)
  have all (w:Vec n): w∈F ↔ ∀j,column (resample x w) j<t:=by
    simp [F,OrdinaryWildThreeHalves.score,Finset.sup'_lt_iff]
  have sub:F⊆R:=fun w a=>(screened_event x w tp).mpr (fun j _=>(all w).mp a j)
  have bad:R\F⊆(Prod.mk x ⁻¹' E):=by
    rintro w ⟨r,f⟩
    have ex:=mt (all w).mpr f
    push_neg at ex
    obtain ⟨j,hj⟩:=ex
    have om:x∈omittedColumn b j:=by
      by_contra z;exact (not_lt.mpr hj) ((screened_event x w tp).mp r j ((mem_keep b x j).mpr z))
    exact ⟨j,om,(min_le_left s s).trans (st.trans hj)⟩
  change |(sample ν n).real F-(sample ν n).real R|≤_
  rw [abs_sub_comm,←measureReal_diff sub fm,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono bad

def scatterZ (Q L b B c:ℝ):=(1+Scatter.scalarPrice Q L)*(1*(2*Scatter.pen (Scatter.colBound Q b) B L c))
def transferZ (B κ U L Q b c:ℝ):=boundZ L (fitDecay c κ) κ U (exp (realCost B L Q b))
def tailZ (B κ U L Q b c η:ℝ):=
  2*(cubicBase κ * fitNoiseConst (fitDecay c κ) κ * exp 1) +
  2*(sumBudget U η (EvenFit.boundZ L (fitDecay c κ) κ U (exp (realCost B L Q b)) *
    exp (fitShift κ U)*exp 1) + fitNoiseConst (fitDecay c κ) κ * exp 1)

def envelopeCost (n:ℕ) (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s z w V K:ℝ) (x:Rows n p):=
  allWidth n P A s z 1 x + 2*allWidth n P A s w V x + K * rate n p^2

theorem screened_expansion [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (mh : 20 ≤ m)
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
      (6*(B+1)*L) (tailZ B κ U L Q b c η) x :=by
  have ln:0≤L:=nonneg_of_mul_nonneg_left (zero_le_one.trans hH)
    (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))
  have near: |min s t-s| *(1+|s|)≤1:=by simp [min_eq_left st]
  have a:=nonlinear_bound data fac wgt gap cp bn bp bu qp ln zero_le_one g ru sn tp near
    ((le_abs_self t).trans sh)
  rw [one_mul] at a
  have r:=large_full_bound data wgt bn match3 kp up cp gap A fac x ap mh good ru small₁ small₂
    sn st hH sh eH qp.le g bp bu tn
  have e:=tangent_bound data wgt bn kp up cp gap A fac x ap mh good ru small₁ small₂
    near hH sh eH (cost_pos bn ln qp.le bp.le) (all_directions wgt bn data g bp qp.le ru hH sh)
    ep central tp
  refine (abs_sub_le _ _ _).trans ((add_le_add a (e.trans (add_le_add
    (mul_le_mul_of_nonneg_left r (by norm_num)) le_rfl))).trans_eq ?_)
  unfold envelopeCost scatterZ transferZ tailZ; ring

end OrdinaryWildThreeHalves.EvenFit.One
