import SelfNormalized.Section819OneTransfer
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

theorem envelope_charge [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (mn:0≤M) (up:0<U) {A:Matrix (Fin p) (Fin p) ℝ}
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    {η s z w V T:ℝ} (ep:0<η) (eu:η<1/2) (central:curve A s∈Icc η (1-η))
    (zn:0≤z) (wn:0≤w) (tn:0≤T) :
    Charge (sample P n) (envelopeCost n P A s z w V T)
       ((totalCost M U η z 1 + 2*totalCost M U η w V + T)*(logSize n p^3/n)):=by
  have a:=(total_estimate (h:=n) (n:=n) (by omega) data fac up ep eu zn central mn 1).1
  have b:=(total_estimate (h:=n) (n:=n) (by omega) data fac up ep eu wn central mn V).1
  have g:=(a.add (b.mul (by norm_num : (0:ℝ)≤2))).shift (mul_nonneg tn (sq_nonneg (rate n p)))
  rw [←rate_squared,add_mul,add_mul,mul_assoc (2:ℝ)]
  exact g

/-- Uniform one-sided conditional expansion for the strict fitted CDF.
One exceptional sample set and one measurable nonnegative width work at
every positive cutoff in the specified window, including random cutoffs.
The restoration term charges only omitted upper-tail winners. -/
theorem uniform_one_sided {η b L:ℝ}
    (wgt : weightClass ν B) (match3:Matches ν) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (ep:0<η) (eu:η<1/2) (mn:0≤M) (bp:0<b) (bu:b≤1) (ln:0≤L):
    ∃ K:ℝ, 0<K ∧
    ∀ (n p:ℕ) [NeZero n] [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ),
    dataClass P M κ U →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s:ℝ, 0≤s → curve A s∈Icc η (1-η) →
    ∃ (E:Set (Rows n p)) (W:Rows n p→ℝ),
    (sample P n).real E ≤ K*(logSize n p^3/n) ∧
    Charge (sample P n) W (K*(logSize n p^3/n)) ∧
    ∀x∉E,∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
      2*(((1/κ)/κ)*t^2+1) ≤ (L*√(logSize n p))^2 →
      |leftFit ν (screen b x) t-affineCDF P A b x t| ≤ W x ∧
      |leftFit ν x t-affineCDF P A b x t| ≤ missed ν b s x + W x :=by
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
  let H:=totalCost M U η z 1+2*totalCost M U η w V+T
  let m:ℝ:=20
  let a₁:=(26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₃:=(4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂:=a₃+L
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ a₃ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have eps : 0 < ε := lt_min (lt_min dp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  let K:= S+6+1/ε^2+|H|
  refine ⟨K,by unfold K;positivity,?_⟩
  intro n p _ _ P A data fac s sn central
  let W:=envelopeCost n P A s z w V T
  have ch : Charge (sample P n) W (K*(logSize n p^3/n)):=by
    have f:=envelope_charge (n:=n) (V:=V) data mn up fac ep eu central zn wn tn
    have h: H ≤ K:=(le_abs_self H).trans (le_add_of_nonneg_left (by positivity))
    have nn:0≤logSize n p^3/n:=by rw [←rate_squared];positivity
    exact ⟨f.meas,f.nn,f.int,f.est.trans (mul_le_mul_of_nonneg_right h nn)⟩
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    let F := {x:Rows n p|¬GoodMid P b Q x}
    have e := (measureReal_union_le (μ:=sample P n) E F).trans
      (add_le_add (ex n p P data su) (middle n p P data ru))
    rw [←add_mul] at e
    refine ⟨E∪F,W,?_,ch,?_⟩
    · rw [←rate_squared]
      exact e.trans (mul_le_mul_of_nonneg_right (show S+6≤K by
        unfold K;linarith only [abs_nonneg H,show 0≤1/ε^2 by positivity]) (sq_nonneg _))
    intro x hx t tp st hH sh eH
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
    have g:GoodMid P b Q x:=by_contra fun h=>hx (Or.inr h)
    have f:=screened_expansion data wgt bn match3 kp up cp gap A fac x rp (le_refl m)
      (fun bad=>hx (Or.inl bad)) ru h₁ small sn st hH sh eH qp g bp bu q ep central tp
    exact ⟨f,(abs_sub_le _ _ _).trans (add_le_add (restore ν b x tp st) f)⟩
  · refine ⟨Set.univ,W,?_,ch,by simp⟩
    rw [←rate_squared,measureReal_univ_eq_one]
    have ll:1/ε^2≤K:=by unfold K;linarith [abs_nonneg H]
    refine ((div_le_iff₀ (by positivity : 0<ε^2)).mp ll).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ eps.le (le_of_not_ge sm) 2) (by unfold K;positivity)

end OrdinaryWildThreeHalves.EvenFit.One
