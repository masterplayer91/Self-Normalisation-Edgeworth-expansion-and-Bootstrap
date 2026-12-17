import SelfNormalized.Section821Lost
import SelfNormalized.Section821All
import SelfNormalized.Section819FixedLocal
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Moving
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
set_option maxHeartbeats 2400000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {f:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

open SelfNormalized.WildCube (curve)
open SelfNormalized.Experiments (maximum)
variable {a G s η γ:ℝ} {H:Table p} {F:Matrix (Fin p) (Fin p) ℝ}

open SelfNormalized.WildCube (Parameters Data)
variable {ν:ProbabilityMeasure ℝ} {B c t Q z β:ℝ}

open WildOrthantGeometry (bil)
open SelfNormalized.WildCube (Parameters Data curve)
theorem tangent_window_crossing {η β u γ b : ℝ}
    (h : Parameters ν B η β M κ U u γ) (bp : 0 < b) (bu : b ≤ 1/8)
    (L : ℝ) {M₀:ℝ} (m₀:1≤M₀) {α : ℝ} (a1:1≤α) (gn₀:0≤G):
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * rate n p^2 ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      AllCaps ν P b t L α x →
      M₀ * |tangentCDF ν b x t-affineCDF P A b x t| < edge P D₀ a₀ s x := by
  have mpos:=zero_lt_one.trans_le m₀
  have w := h.weights
  have wt : weightClass ν B := ⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn : 0 ≤ B := by
    obtain ⟨x,hx⟩ := w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨d,dp,g⟩ := gap_of_density w.1
  obtain ⟨R,S,δ,rp,sp,tp,_,ex⟩ := band_exception (M:=M) (K:=U) h.lower bp (by linarith : b ≤ 1) bn (le_refl 0)
  let a := fitDecay d κ
  let z := boundZ L a κ U α
  let V := 6*(B+1)*L
  have ap : 0 < a := fit_decay_pos dp h.lower
  have zn : 0 ≤ z := zero_le_one.trans (boundZ_pos a1)
  obtain ⟨F,fp,cc⟩ := cost_all h (by positivity : 0 ≤ (2*M₀)*((2*z)*exp (fitShift κ U))) V gn₀
  let tail:=sumBudget U η (z * exp (fitShift κ U) * exp 1) + fitNoiseConst a κ * exp 1
  have tailn:0≤tail:=by have := fit_noise_const_nn a κ;unfold tail sumBudget;positivity
  let Y := (2*M₀)*(2*fitNoiseConst a κ*exp 1 + tail)
  have yn : 0 ≤ Y := by have := fit_noise_const_nn a κ; unfold Y; positivity
  obtain ⟨F',fp',ff⟩ := lost_strip h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt bp bu yn gn₀
  let m := (20 : ℝ)
  let a₁ := (26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₃ := (4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂ := a₃ + |L|
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ a₃ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have ep : 0 < ε := lt_min (lt_min tp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  refine ⟨S+F+F'+1/ε^2,by positivity,?_⟩
  intro n p _ _ P A data fac s central D₀ a₀ size₀
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    let Z : Set (Rows n p) := {x | edge P D₀ a₀ s x ≤ allWidth n P A s ((2*M₀)*((2*z)*exp (fitShift κ U))) V x}
    have e := (measureReal_union_le (μ:=sample P n) E Z).trans
      (add_le_add (ex n p P (Move.design data) su) (cc n p P A data fac s central D₀ a₀ size₀))
    let Z' : Set (Rows n p) := {x | edge P D₀ a₀ s x ≤ Y*(fraction b x+rate n p^2)}
    have e' := (measureReal_union_le (μ:=sample P n) (E∪Z) Z').trans
      (add_le_add e (ff n p P A (Move.design data) (single_gap zero_lt_one data) fac s central D₀ a₀ size₀))
    rw [←add_mul,←add_mul] at e'
    refine ⟨(E∪Z)∪Z',e'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (sq_nonneg _)),?_⟩
    intro x hx t tpos st hH sh eH rc
    have hp:0≤a₃:=by unfold a₃ uniformOrderConstant; positivity
    have small:a₃*rate n p ≤ 1:=(mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (abs_nonneg L)) rn).trans h₂
    have bound:L*rate n p≤1:= (mul_le_mul_of_nonneg_right
      ((le_abs_self L).trans (le_add_of_nonneg_left hp)) rn).trans h₂
    have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
    have pn:=zero_lt_one.trans_le np
    have tn:|t|≤n:=by
      rw [rate_sqrt_form,←mul_div_assoc,div_le_iff₀ (sqrt_pos.mpr pn),one_mul] at bound
      have cmp:=mul_le_mul_of_nonneg_left (logSize_ge_one n p) (zero_le_one.trans hH)
      refine sh.trans (le_trans ?_ (show √(n:ℝ)≤n from Real.sqrt_le_iff.mpr ⟨pn.le, by nlinarith⟩))
      linarith only [cmp,bound]
    have q := large_full_bound (Move.design data) wt bn h.lower (h.lower.trans_le h.ordered)
      dp g A fac x rp (le_refl m) (b:=b) (fun he => hx (Or.inl (Or.inl he)))
      ru h₁ small (min_le_right s t) hH sh eH a1 rc bp (by linarith) tn
    have qw : allWidth n P A s ((2*M₀)*((2*z)*exp (fitShift κ U))) V x < edge P D₀ a₀ s x :=
      not_le.mp (fun i => hx (Or.inl (Or.inr i)))
    have qn : Y*(fraction b x+rate n p^2) < edge P D₀ a₀ s x :=
      not_le.mp (fun i => hx (Or.inr i))
    have f : 0 ≤ fraction b x := by unfold fraction; positivity
    have qy := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left f) yn).trans_lt qn
    have shift := fit_shift_width (Move.design data) h.lower (h.lower.trans_le h.ordered)
      A fac x (by positivity : 0 ≤ 2*z) st V
    have twice:(2*M₀)*allWidth n P A (min s t) (2*z) V x < edge P D₀ a₀ s x:=
      (mul_le_mul_of_nonneg_left shift (by positivity:0≤2*M₀)).trans_lt
       ((up_width P A s V x (by positivity) (by linarith:1≤2*M₀)).trans_lt qw)
    have levelest:=end_level (Move.design data) wt bn h.lower (h.lower.trans_le h.ordered)
      dp g A fac x rp (le_refl m) (b:=b) (fun he => hx (Or.inl (Or.inl he)))
      ru h₁ small st hH sh eH a1 rc h.eta_pos central tpos
    have ratep:0<rate n p:=by
      have en:=zero_lt_one.trans_le (logSize_ge_one n p)
      rw [rate_sqrt_form];positivity
    have er:=tangent_error ν P A b x tpos (order_drop ratep ru).1
    refine (mul_le_mul_of_nonneg_left (er.trans (add_le_add q levelest)) mpos.le).trans_lt ?_
    change M₀*(allWidth n P A (min s t) (2*z) V x+2*fitNoiseConst a κ*exp 1*rate n p^2+
      tail*rate n p^2) < edge P D₀ a₀ s x
    unfold Y at qy
    linarith only [twice,qy]
  · refine ⟨Set.univ,?_,fun x hx => False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e := pow_le_pow_left₀ ep.le (le_of_not_ge sm) 2
    have f : 1 ≤ 1/ε^2*rate n p^2 := by
      rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))





open WildOrthantGeometry (bil)
open SelfNormalized.WildCube (Parameters Data curve)
theorem tangent_CDF_crossing {η β u γ L M₀: ℝ}
    (h : Parameters ν B η β M κ U u γ) (cp : 0 < c) (cu : c ≤ 1/8) (ln:0≤L) (m₀:1≤M₀) (gn₀:0≤G):
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∀(D₀:Table p)(a₀:ℝ),a₀^2*gramMass D₀^2≤G*logSize 1 p →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      M₀ * |tangentCDF ν c x t-affineCDF P A c x t| < edge P D₀ a₀ s x := by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  obtain ⟨α,a1,e⟩:=real_tilt_all (κ:=κ) (U:=U) wt h.moment cp (by linarith:c≤1) ln
  obtain ⟨K,kp,win⟩:=tangent_window_crossing h cp cu L m₀ a1 gn₀
  refine ⟨K+6,by positivity,?_⟩
  intro n p _ _ P A data fac s central D₀ a₀ size₀
  obtain ⟨E,ee,inside⟩:=win n p P A data fac s central D₀ a₀ size₀
  obtain ⟨F,ff,cap⟩:=e n p P (Move.design data)
  refine ⟨E∪F,(measureReal_union_le ..).trans ((add_le_add ee ff).trans_eq
    (by rw [←add_mul,rate_squared])),?_⟩
  intro x hx t tpos near high sh en
  exact inside x (fun z=>hx (Or.inl z)) t tpos near high sh en
    (cap x (fun z=>hx (Or.inr z)) t high sh)



end OrdinaryWildThreeHalves.EvenFit.Moving
