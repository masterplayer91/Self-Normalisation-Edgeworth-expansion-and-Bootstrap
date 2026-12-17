import SelfNormalized.Section819RefitJoint
import SelfNormalized.Section820ProxyMid
import SelfNormalized.Section820ProxyTransfer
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

theorem paired_law {η b L R Q:ℝ} (b₀:ℝ) (rp:0<R) (qp:0<Q)
    (wgt : weightClass ν B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (bp:0<b) (bu:b≤1) (ln:0≤L):
    ∃ K:ℝ, 0<K ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃W:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) W (K*(logSize n p^3/n)) ∧
    ∀x w, let y:=bandProxy b₀ b x w
          regular M κ B b R Q P y →
          ∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
          2*(((1/κ)/κ)*t^2+1) ≤ (L*√(logSize n p))^2 →
          |leftFit ν (screen b y) t-clippedFormula P A b y t| ≤ W (x,w) :=by
  obtain ⟨v,hv⟩:=wgt.2.2.exists
  have bn:0≤B:=(abs_nonneg v).trans hv
  let δ:ℝ:=1
  have dp:0<δ:=zero_lt_one
  let a:=fitDecay c κ
  have ap:0<a:=fit_decay_pos cp kp
  let V:=6*(B+1)*L
  let z:=scatterZ Q L b B c
  let w:=transferZ B κ U L Q b c
  let T:=tailZ B κ U L Q b c η
  have zn:0≤z:=by
    have h:=Scatter.scalarPrice_nn Q L
    have f:=Scatter.pen_nonneg (Scatter.colBound Q b) B L cp
    unfold z scatterZ;positivity
  have wn:0≤w:=zero_le_one.trans (boundZ_pos (cost_pos bn ln qp.le bp.le))
  have tn:0≤T:=by
    have f:=fit_noise_const_nn (fitDecay c κ) κ
    have h:=zero_le_one.trans (cubicBase_one κ)
    unfold T tailZ sumBudget;positivity
  obtain ⟨H,hp₀,ch⟩:=refit_envelope (κ:=κ) wgt mn up ep zn wn tn V
  let m:ℝ:=20
  let a₁:=(26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₃:=(4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂:=a₃+L
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ a₃ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have eps : 0 < ε := lt_min (lt_min dp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  let K:= 1+1/ε^2+H
  refine ⟨K,by unfold K;positivity,?_⟩
  intro n p _ _ P A data fac s sn central
  let μ:=(sample P n).prod (sample ν n)
  have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    have h:=ch n p P A data fac s central
    refine ⟨_,⟨h.meas,h.nn,h.int,h.est.trans (mul_le_mul_of_nonneg_right
      (show H≤K from le_add_of_nonneg_left (by positivity)) (by rw [←rate_squared]; positivity))⟩,?_⟩
    intro x₀ w₀ x hx t tp st hH sh eH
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
    have f:=paired_expansion data wgt bn match3 kp up cp gap A fac x (proxy_agrees bp.le b₀ x₀ w₀) rp (le_refl m)
      hx.1 ru h₁ small sn st hH sh eH qp hx.2 bp bu q ep central tp
    have u:=clamp_distance (y:=affineCDF P A b x t)
      (show leftFit ν (screen b x) t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)
    exact u.trans ((min_le_right ..).trans f)
  · have ll:1/ε^2≤K:=by unfold K;linarith
    have one:1≤K*(logSize n p^3/n):=by
      rw [←rate_squared]
      refine ((div_le_iff₀ (by positivity : 0<ε^2)).mp ll).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eps.le (le_of_not_ge sm) 2) (by unfold K;positivity)
    refine ⟨fun _=>1,
      ⟨measurable_const,fun _=>zero_le_one,integrable_const _,by simpa using one⟩,?_⟩
    intro x w y _ t _ _ _ _ _
    exact (clamp_distance (y:=affineCDF P A b y t)
      (show leftFit ν (screen b y) t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)).trans
      (min_le_left ..)

end OrdinaryWildThreeHalves.EvenFit.One
