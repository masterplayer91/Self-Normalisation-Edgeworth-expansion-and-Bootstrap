import SelfNormalized.Section822RankSignedPath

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

theorem signed_kernel {R Q:ℝ} (rp:0<R) (qp:0<Q)
    (wgt : weightClass ν B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (bp:0<b) (bu:b≤1) (Y L₀:ℝ):
    ∃ε z w V T:ℝ,0<ε ∧ 0≤z ∧ 0≤w ∧ 0≤T ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    rate n p≤ε → p<truncOrder (rate n p) →
    ∀s:ℝ, 0≤s → |s|≤Y → ∀x:Rows n p,
      regular M κ B b R Q P x → keepColumns b x=Finset.univ →
      ∀t:ℝ, |t|≤L₀*√(logSize n p) →
      |leftFit ν x t-fullFormula P A x t|≤envelopeCost n P A s z w V T x:=by
  obtain ⟨v,hv⟩:=wgt.2.2.exists
  have bn:0≤B:=(abs_nonneg v).trans hv
  let L:=passCap κ L₀
  have ln:0≤L:=sqrt_nonneg _
  let δ:ℝ:=1
  have dp:0<δ:=zero_lt_one
  let a:=fitDecay c κ
  have ap:0<a:=fit_decay_pos cp kp
  let V:=6*(B+1)*L
  let z:=(2*scatterZ Q L b B c)*grow κ U Y
  let w:=transferZ B κ U L Q b c*grow κ U Y
  let T:=cubicBase κ * fitNoiseConst (fitDecay c κ) κ * exp 1
  have zn:0≤z:=by
    have h:=Scatter.scalarPrice_nn Q L
    have f:=Scatter.pen_nonneg (Scatter.colBound Q b) B L cp
    unfold z scatterZ grow;positivity
  have wn:0≤w:=mul_nonneg (zero_le_one.trans (boundZ_pos (cost_pos bn ln qp.le bp.le))) (grow_positive ..).le
  have tn:0≤T:=by
    have f:=fit_noise_const_nn (fitDecay c κ) κ
    have h:=zero_le_one.trans (cubicBase_one κ)
    unfold T;positivity
  let m:ℝ:=20
  let a₁:=(26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₃:=(4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂:=a₃+L
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ a₃ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have eps : 0 < ε := lt_min (lt_min dp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))

  refine ⟨ε,z,w,V,T,eps,zn,wn,tn,?_⟩
  intro n p _ _ P A data fac sm mp s sn sy x hx all t bound₀
  obtain ⟨hH,sh,eH⟩:=pass_bounds kp (logSize_ge_one n p) bound₀
  obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
      rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
    simpa only [ε, le_min_iff] using sm
  have rn : 0 ≤ rate n p := (positive_rate n p).le
  have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
  have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
  have hp:0≤a₃:=by unfold a₃ uniformOrderConstant; positivity
  have small:a₃*rate n p ≤ 1:=(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ln) rn).trans h₂
  have bound:L*rate n p≤1:=(mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) rn).trans h₂
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have pn:=zero_lt_one.trans_le np
  have q:|t|≤n:=by
    rw [rate_sqrt_form,←mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr pn),one_mul] at bound
    have cmp:=mul_le_mul_of_nonneg_left (logSize_ge_one n p) (zero_le_one.trans hH)
    refine sh.trans (le_trans ?_ (show √(n:ℝ)≤n from Real.sqrt_le_iff.mpr ⟨pn.le, by nlinarith⟩))
    linarith only [cmp,bound]

  have f:=signed_expansion data wgt bn match3 kp up cp gap A fac x rp (le_refl m)
    hx.1 ru h₁ small sn sy hH sh eH qp hx.2 bp bu q all mp
  have u:=clamp_distance (y:=fullCDF P A x t)
    (show leftFit ν x t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)
  exact u.trans ((min_le_right ..).trans f)

end OrdinaryWildThreeHalves.EvenFit.One
