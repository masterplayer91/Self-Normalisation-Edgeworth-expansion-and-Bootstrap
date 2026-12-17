import SelfNormalized.Section819RefitEnvelope
import SelfNormalized.Section818Cover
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

/-- A single set of deterministic diagnostics for both fits. Its probability
is bounded here under the original row law. The estimates of the smooth
part of the remainder use the actual joint resampling law. -/
def regular (M κ B b R Q:ℝ) (P:ProbabilityMeasure (Vec p)) (x:Rows n p):Prop :=
  x∉originalLinearBandBad M κ B b R 0 ∧ GoodMid P b Q x

def clippedFormula (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (b:ℝ) (x:Rows n p) (t:ℝ):=max 0 (min 1 (affineCDF P A b x t))

/-- Joint estimate on centered refits. The leading formula is projected to
[0,1] for large errors. No entries of the data or the multipliers are clipped. -/
theorem refitted_law {η b L:ℝ}
    (wgt : weightClass ν B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (bp:0<b) (bu:b≤1) (ln:0≤L):
    ∃ K R Q:ℝ, 0<K ∧ 0<R ∧ 0<Q ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    (sample P n).real {x|¬regular M κ B b R Q P x}≤K*(logSize n p^3/n) ∧
    ∃W:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) W (K*(logSize n p^3/n)) ∧
    ∀x w, let y:=resample x w
          regular M κ B b R Q P y →
          ∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
          2*(((1/κ)/κ)*t^2+1) ≤ (L*√(logSize n p))^2 →
          |leftFit ν y t-clippedFormula P A b y t| ≤ missed ν b s y + W (x,w) :=by
  obtain ⟨v,hv⟩:=wgt.2.2.exists
  have bn:0≤B:=(abs_nonneg v).trans hv
  obtain ⟨R,S,δ,rp,sp,dp,_,ex⟩:=band_exception (M:=M) (K:=U) kp bp bu bn (le_refl 0)
  obtain ⟨Q,qp,middle⟩:=good_mid (κ:=κ) (K:=U) mn bp bu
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
  let K:= S+6+1/ε^2+H
  refine ⟨K,R,Q,by unfold K;positivity,rp,qp,?_⟩
  intro n p _ _ P A data fac s sn central
  let μ:=(sample P n).prod (sample ν n)
  have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    let F := {x:Rows n p|¬GoodMid P b Q x}
    have e := (measureReal_union_le (μ:=sample P n) E F).trans
      (add_le_add (ex n p P data su) (middle n p P data ru))
    rw [←add_mul] at e
    have h:=ch n p P A data fac s central
    have sel:{x:Rows n p|¬regular M κ B b R Q P x}⊆ E∪F:=by
      intro x hx;by_cases v:x∈E
      · exact Or.inl v
      · exact Or.inr fun g=>hx ⟨v,g⟩
    refine ⟨?_,_,⟨h.meas,h.nn,h.int,h.est.trans (mul_le_mul_of_nonneg_right
      (show H≤K from le_add_of_nonneg_left (by positivity)) (by rw [←rate_squared]; positivity))⟩,?_⟩
    · rw [←rate_squared]
      exact ((measureReal_mono sel).trans e).trans (mul_le_mul_of_nonneg_right
        (show S+6≤K by unfold K;linarith only [hp₀,show 0≤1/ε^2 by positivity]) (sq_nonneg _))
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
    have f:=screened_expansion data wgt bn match3 kp up cp gap A fac x rp (le_refl m)
      hx.1 ru h₁ small sn st hH sh eH qp hx.2 bp bu q ep central tp
    have u:=clamp_distance (y:=affineCDF P A b x t)
      (show leftFit ν x t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)
    exact u.trans ((min_le_right ..).trans ((abs_sub_le _ _ _).trans (add_le_add (restore ν b x tp st) f)))
  · have ll:1/ε^2≤K:=by unfold K;linarith
    have one:1≤K*(logSize n p^3/n):=by
      rw [←rate_squared]
      refine ((div_le_iff₀ (by positivity : 0<ε^2)).mp ll).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eps.le (le_of_not_ge sm) 2) (by unfold K;positivity)
    refine ⟨measureReal_le_one.trans one,fun _=>1,
      ⟨measurable_const,fun _=>zero_le_one,integrable_const _,by simpa using one⟩,?_⟩
    intro x w y _ t _ _ _ _ _
    exact (clamp_distance (y:=affineCDF P A b y t)
      (show leftFit ν y t∈Icc (0:ℝ) 1 from ⟨measureReal_nonneg,measureReal_le_one⟩)).trans
      ((min_le_left ..).trans (le_add_of_nonneg_left measureReal_nonneg))

end OrdinaryWildThreeHalves.EvenFit.One
