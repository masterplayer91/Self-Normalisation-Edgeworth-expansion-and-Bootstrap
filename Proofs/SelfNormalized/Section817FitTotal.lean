import SelfNormalized.Section817FitSlack

/-! Sum of the actual unsmoothed absolute errors over the retained
small-width blocks, plus the Gaussian masses of the remaining retained
blocks. No smoothing or clipping appears in the first branch. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 550000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open scoped Classical in
def fitFullBlock (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (B L b s t : ℝ)
    (x : Rows n p) (J : Finset (Fin p)) (o : Orient p) : ℝ :=
  let j := coreIndex J
  let Q := law o P
  let F := factor o A
  let R := fun i => F (j i)
  let y := rows o x
  if J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧ (∀ l, x ∉ omittedColumn b (j l)) then
    if fitBlockWidth P B L J x ≤ 1/16 then
      |fitRawOrthant ν j y t (flatCut t) - signedRawOrthant Q R j y t (flatCut t)|
    else upperIntersection F J s
  else 0

def fitFull (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (B L b s t : ℝ) (x : Rows n p) :=
  ∑ J : Finset (Fin p), avg (fun o => (2:ℝ)^J.card*fitFullBlock ν P A B L b s t x J o)


theorem fit_full_bound [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (mh : 12 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (st : s ≤ t) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)

    :
    2 * fitFull ν P A B L b s t x ≤
      allWidth n P A s (2*fitZ L (fitDecay c κ) κ U) (6*(B+1)*L) x +
      2 * fitNoiseConst (fitDecay c κ) κ * exp 1 * rate n p^2 := by
  classical
  let a := fitDecay c κ
  let z := fitZ L a κ U
  let V := 6*(B+1)*L
  let D := logSize n p
  let H := L*√D
  let K := 2*fitNoiseConst a κ*rate n p^2
  let price (J : Finset (Fin p)) := K*((2:ℝ)^J.card*(exp D^J.card)⁻¹)
  have kn : 0 ≤ K := by have := fit_noise_const_nn a κ; unfold K; positivity
  have sumP : (∑ J, price J) ≤ 2*fitNoiseConst a κ*exp 1*rate n p^2 := by
    unfold price
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left fit_subset_sum kn).trans_eq (by unfold K;ring)
  refine le_trans ?_ (add_le_add_left sumP _)
  rw [fitFull,mul_sum,allWidth,←sum_add_distrib]
  apply sum_le_sum
  intro J _
  change 2 * avg _ ≤ weight A s (2*z) J * fitBlockWidth P B L J x + price J
  rw [←avg_mul, mul_comm (weight ..),weight,←avg_mul]
  apply le_trans _ (le_of_eq (congrArg (fun u => _ + u) (avg_const p (price J))))
  dsimp only
  rw [←avg_add]
  apply avg_le
  intro o
  let W := fitBlockWidth P B L J x
  let Q := law o P
  let F := factor o A
  let y := rows o x
  let j : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding
  let R := fun i => F (j i)
  let G := upperIntersection F J s
  have wn : 0 ≤ W := width_nn ..
  have gn : 0 ≤ G := measureReal_nonneg
  have zp : 0 ≤ z := zero_le_one.trans (fitZ_pos ..)
  have pn : 0 ≤ price J := by unfold price; positivity
  have nn : 0 ≤ W * ((2*(2*z))^J.card * G) + price J := by positivity
  have m1 : 1 ≤ m := by linarith
  have term := fit_bill data wgt bn kp up cp gap A fac x ap m1 good ru small₁ small₂
    st hH sh eH J o
  by_cases h : J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧
      (∀ l,x ∉ omittedColumn b (coreIndex J l))
  · have k1 := (Finset.mem_Icc.mp h.1).1
    have q : 2 * ((2:ℝ)^J.card * fitBill ν P A B L a m b s t x J o) ≤
        W * ((2*(2*z))^J.card * G) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left term
        (by positivity : 0 ≤ (2:ℝ)^J.card)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      have d : 2 ≤ (2:ℝ)^J.card := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k1
      change 2 * ((2:ℝ)^J.card * (W * (z^J.card * G))) ≤ _
      exact (mul_le_mul_of_nonneg_right d (by positivity)).trans_eq (by simp only [mul_pow]; ring)
    refine le_trans ?_ (add_le_add_right q (price J))
    unfold fitFullBlock fitBill
    dsimp only
    rw [if_pos h,if_pos h]
    split_ifs with sm
    · have af : ∀ i l,(∑ r,R i r*R l r) = pop j Q i l := fun i l => factor_ok o fac (j i) (j l)
      have eq : width (V*(1+J.card)*√D) (pop j Q) j y = W := flip_width o j x P _
      have hv : H ≤ V*(1+J.card)*√D := by
        rw [show V*(1+J.card)*√D = (6*(B+1)*(1+J.card))*H by unfold V H;ring]
        apply le_mul_of_one_le_left (zero_le_one.trans hH)
        exact one_le_mul_of_one_le_of_one_le (by linarith) (by simp)
      have cap := fit_signed_norm (rotated o P data) kp up R j af y (hH.trans hv)
        (sh.trans hv) (eq.le.trans sm)
      have slim := fit_noise_slack (a:=a) (n:=n) mh (sqrt_nonneg _) cap k1
        (Finset.card_le_univ J |>.trans_eq (Fintype.card_fin p))
      have r := mul_le_mul_of_nonneg_left slim (by positivity : 0 ≤ 2 * (2:ℝ)^J.card)
      have eqp : 2*(2:ℝ)^J.card * (fitNoiseConst a κ * rate n p^2 * (exp D^J.card)⁻¹) =
          price J := by unfold price K; ring
      rw [eqp] at r
      have rel (v u : ℝ) (hh : 2*(2:ℝ)^J.card*u ≤ price J) :
          2*((2:ℝ)^J.card*v) ≤ 2*((2:ℝ)^J.card*max 0 (v-u)) + price J := by
        linarith only [hh,mul_le_mul_of_nonneg_left (le_max_right 0 (v-u))
          (by positivity : 0 ≤ 2*(2:ℝ)^J.card)]
      exact rel _ _ r
    · exact le_add_of_nonneg_right pn
  · unfold fitFullBlock
    dsimp only
    rw [if_neg h,mul_zero,mul_zero]
    exact nn

open SelfNormalized.WildCube (Parameters Data curve)

theorem fit_full_crossing {η β u γ b : ℝ}
    (h : Parameters ν B η β M κ U u γ) (bp : 0 < b) (bu : b ≤ 1/8)
    (L : ℝ) :
    ∃ K : ℝ, 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * rate n p^2 ∧
    ∀ x ∉ E, ∀ t : ℝ, s ≤ t → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      fitFull ν P A B L b s t x < FineStrip.boundary s x := by
  have w := h.weights
  have wt : weightClass ν B := ⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn : 0 ≤ B := by
    obtain ⟨x,hx⟩ := w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨d,dp,g⟩ := gap_of_density w.1
  obtain ⟨R,S,δ,rp,sp,tp,_,ex⟩ := band_exception (M:=M) (K:=U) h.lower bp (by linarith : b ≤ 1) bn (le_refl 0)
  let a := fitDecay d κ
  let z := fitZ L a κ U
  let V := 6*(B+1)*L
  have ap : 0 < a := fit_decay_pos dp h.lower
  have zn : 0 ≤ z := zero_le_one.trans (fitZ_pos ..)
  obtain ⟨F,fp,cc⟩ := cost_all h (by positivity : 0 ≤ 2*z) V
  let Y := 2*fitNoiseConst a κ*exp 1
  have yn : 0 ≤ Y := by have := fit_noise_const_nn a κ; unfold Y; positivity
  obtain ⟨F',fp',ff⟩ := lost_strip h.freq_pos h.gap_lo h.gap_hi h.moment
    (h.lower.trans_le h.ordered) h.eta_pos h.eta_lt bp bu yn
  let m := (12 : ℝ)
  let a₁ := (26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂ := (4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  have p1 : 0 < a₁+1 := by unfold a₁ m uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have ep : 0 < ε := lt_min (lt_min tp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  refine ⟨S+F+F'+1/ε^2,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    let Z : Set (Rows n p) := {x | FineStrip.boundary s x ≤ allWidth n P A s (2*z) V x}
    have e := (measureReal_union_le (μ:=sample P n) E Z).trans
      (add_le_add (ex n p P (Move.design data) su) (cc n p P A data fac s central))
    let Z' : Set (Rows n p) := {x | FineStrip.boundary s x ≤ Y*(fraction b x+rate n p^2)}
    have e' := (measureReal_union_le (μ:=sample P n) (E∪Z) Z').trans
      (add_le_add e (ff n p P A (Move.design data) (single_gap zero_lt_one data) fac s central))
    rw [←add_mul,←add_mul] at e'
    refine ⟨(E∪Z)∪Z',e'.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (sq_nonneg _)),?_⟩
    intro x hx t st hH sh eH
    have q := fit_full_bound (Move.design data) wt bn h.lower (h.lower.trans_le h.ordered)
      dp g A fac x rp (le_refl m) (b:=b) (fun he => hx (Or.inl (Or.inl he)))
      ru h₁ h₂ st hH sh eH
    have qw : allWidth n P A s (2*z) V x < FineStrip.boundary s x :=
      not_le.mp (fun i => hx (Or.inl (Or.inr i)))
    have qn : Y*(fraction b x+rate n p^2) < FineStrip.boundary s x :=
      not_le.mp (fun i => hx (Or.inr i))
    have f : 0 ≤ fraction b x := by unfold fraction; positivity
    have qy := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left f) yn).trans_lt qn
    have r := q.trans_lt (add_lt_add qw qy)
    linarith only [r]
  · refine ⟨Set.univ,?_,fun x hx => False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e := pow_le_pow_left₀ ep.le (le_of_not_ge sm) 2
    have f : 1 ≤ 1/ε^2*rate n p^2 := by
      rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
end
