import SelfNormalized.Section818RealWindow
import SelfNormalized.Section818LargeLevel
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open SelfNormalized.WildCube (Parameters Data curve)

theorem tangent_width_window {η β u γ b : ℝ}
    (h : Parameters ν B η β M κ U u γ) (bp : 0 < b) (bu : b ≤ 1/8)
    (L : ℝ) {α : ℝ} (a1:1≤α) :
    ∃ K z V Y : ℝ, 0 < K ∧ 0 ≤ z ∧ 0 ≤ Y ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * rate n p^2 ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      AllCaps ν P b t L α x →
      |tangentCDF ν b x t-affineCDF P A b x t| ≤ allWidth n P A s z V x + Y * rate n p^2 := by
  have w := h.weights
  have wt : weightClass ν B := ⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn : 0 ≤ B := by
    obtain ⟨x,hx⟩ := w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨d,dp,g⟩ := gap_of_density w.1
  obtain ⟨R,S,δ,rp,sp,tp,_,ex⟩ := band_exception (M:=M) (K:=U) h.lower bp (by linarith only [bu] : b ≤ 1) bn (le_refl 0)
  let a := fitDecay d κ
  let z := boundZ L a κ U α
  let V := 6*(B+1)*L
  have ap : 0 < a := fit_decay_pos dp h.lower
  have zn : 0 ≤ z := zero_le_one.trans (boundZ_pos a1)
  let tail:=sumBudget U η (z * exp (fitShift κ U) * exp 1) + fitNoiseConst a κ * exp 1
  have tailn:0≤tail:=by have := fit_noise_const_nn a κ;unfold tail sumBudget;positivity
  let Y := 2*fitNoiseConst a κ*exp 1 + tail
  have yn : 0 ≤ Y := by have := fit_noise_const_nn a κ; unfold Y; positivity
  let m := (20 : ℝ)
  let a₁ := (26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₃ := (4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂ := a₃ + |L|
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ a₃ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have ep : 0 < ε := lt_min (lt_min tp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  refine ⟨S+1/ε^2,(2*z)*exp (fitShift κ U),V,Y,by positivity,by positivity,yn,?_⟩
  intro n p _ _ P A data fac s central
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    have e := ex n p P (Move.design data) su
    refine ⟨E,e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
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
      dp g A fac x rp (le_refl m) (b:=b) hx
      ru h₁ small (min_le_right s t) hH sh eH a1 rc bp (by linarith only [bu]) tn
    have shift := fit_shift_width (Move.design data) h.lower (h.lower.trans_le h.ordered)
      A fac x (by positivity : 0 ≤ 2*z) st V
    have levelest:=end_level (Move.design data) wt bn h.lower (h.lower.trans_le h.ordered)
      dp g A fac x rp (le_refl m) (b:=b) hx
      ru h₁ small st hH sh eH a1 rc h.eta_pos central tpos
    have ratep:0<rate n p:=by
      have en:=zero_lt_one.trans_le (logSize_ge_one n p)
      rw [rate_sqrt_form];positivity
    have er:=tangent_error ν P A b x tpos (order_drop ratep ru).1
    refine (er.trans (add_le_add q levelest)).trans ?_
    change allWidth n P A (min s t) (2*z) V x+2*fitNoiseConst a κ*exp 1*rate n p^2+
      tail*rate n p^2 ≤ _
    rw [add_assoc,←add_mul]
    exact add_le_add shift le_rfl
  · refine ⟨Set.univ,?_,fun x hx => False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e := pow_le_pow_left₀ ep.le (le_of_not_ge sm) 2
    have f : 1 ≤ 1/ε^2*rate n p^2 := by
      rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))



/-- Simultaneous retained strict tangent CDF expansion at all positive thresholds
in the window. One exceptional event covers all thresholds. This compares
the genuine unsmoothed tangent law to the signed affine sieve. -/
theorem tangent_width {η β u γ L: ℝ}
    (h : Parameters ν B η β M κ U u γ) (cp : 0 < c) (cu : c ≤ 1/8) (ln:0≤L) :
    ∃ K z V Y : ℝ, 0 < K ∧ 0 ≤ z ∧ 0 ≤ Y ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * (logSize n p^3/n) ∧
    ∀ x ∉ E, ∀ t : ℝ, 0 < t → (|min s t-s| * (1+|s|) ≤ 1) → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      |tangentCDF ν c x t-affineCDF P A c x t| ≤ allWidth n P A s z V x + Y * rate n p^2 := by
  have w:=h.weights
  have wt:weightClass ν B:=⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  obtain ⟨α,a1,e⟩:=real_tilt_all (κ:=κ) (U:=U) wt h.moment cp (by linarith:c≤1) ln
  obtain ⟨K,z,V,Y,kp,zn,yn,win⟩:=tangent_width_window h cp cu L a1
  refine ⟨K+6,z,V,Y,by positivity,zn,yn,?_⟩
  intro n p _ _ P A data fac s central
  obtain ⟨E,ee,inside⟩:=win n p P A data fac s central
  obtain ⟨F,ff,cap⟩:=e n p P (Move.design data)
  refine ⟨E∪F,(measureReal_union_le ..).trans ((add_le_add ee ff).trans_eq
    (by rw [←add_mul,rate_squared])),?_⟩
  intro x hx t tpos near high sh en
  exact inside x (fun z=>hx (Or.inl z)) t tpos near high sh en
    (cap x (fun z=>hx (Or.inr z)) t high sh)


end OrdinaryWildThreeHalves.EvenFit
end
