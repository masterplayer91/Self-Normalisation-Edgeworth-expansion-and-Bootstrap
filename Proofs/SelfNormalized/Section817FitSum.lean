import SelfNormalized.Section817FitSigned

/-! All retained blocks and signs. At a large-width block we charge
the Gaussian intersection, separately from the fitted probability.
The fitted statistic and the bootstrap algorithm are unchanged. -/

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def fitBlockWidth (P : ProbabilityMeasure (Vec p)) (B L : ℝ)
    (J : Finset (Fin p)) (x : Rows n p) :=
  width ((6*(B+1)*L)*(1+J.card)*√(logSize n p)) (pop (coreIndex J) P) (coreIndex J) x

def fitZ (L a κ U : ℝ) := (16+fitMult a) * (1+fitBasis L a κ U)

theorem fitZ_pos (L a κ U : ℝ) : 1 ≤ fitZ L a κ U := by
  have h : 0 ≤ fitMult a := by unfold fitMult fitAbsorb;positivity
  have v : 0 ≤ fitBasis L a κ U := by unfold fitBasis;positivity
  unfold fitZ
  exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)

theorem fitZ_ge (L a κ U : ℝ) (k1 : 1 ≤ k) :
    16 ≤ fitZ L a κ U ^ k ∧ fitMult a * fitBasis L a κ U ^ k ≤ fitZ L a κ U ^ k := by
  have h : 0 ≤ fitMult a := by unfold fitMult fitAbsorb;positivity
  have v : 0 ≤ fitBasis L a κ U := by unfold fitBasis;positivity
  have l : 16+fitMult a ≤ (16+fitMult a)^k := by
    simpa using pow_le_pow_right₀ (by linarith : 1 ≤ 16+fitMult a) k1
  unfold fitZ
  rw [mul_pow]
  constructor
  · exact (show (16:ℝ) ≤ (16+fitMult a)^k from (le_add_of_nonneg_right h).trans l).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith)))
  · exact mul_le_mul (by linarith) (pow_le_pow_left₀ v (by linarith) _)
      (by positivity) (by positivity)

/- Positive part of the desmoothed residual beyond the explicit
smoothing noise. The wider branch records Gaussian mass only. -/
open scoped Classical in
def fitBill (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (B L a m b s t : ℝ)
    (x : Rows n p) (J : Finset (Fin p)) (o : Orient p) : ℝ :=
  let j := coreIndex J
  let Q := law o P
  let F := factor o A
  let R := fun i => F (j i)
  let y := rows o x
  if J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧ (∀ l, x ∉ omittedColumn b (j l)) then
    if fitBlockWidth P B L J x ≤ 1/16 then
      max 0 (|fitRawOrthant ν j y t (flatCut t) - signedRawOrthant Q R j y t (flatCut t)| -
        fitNoise J.card a (fitSignedNorm Q R j y t) (m*J.card*logSize n p))
    else upperIntersection F J s
  else 0

def fitLedger (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (B L a m b s t : ℝ) (x : Rows n p) :=
  ∑ J : Finset (Fin p), avg (fun o => (2:ℝ)^J.card*fitBill ν P A B L a m b s t x J o)

theorem fit_bill [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (m1 : 1 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (st : s ≤ t) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)
    (J : Finset (Fin p)) (o : Orient p) :
    fitBill ν P A B L (fitDecay c κ) m b s t x J o ≤
      fitBlockWidth P B L J x * (fitZ L (fitDecay c κ) κ U ^ J.card *
        upperIntersection (factor o A) J s) := by
  classical
  let W := fitBlockWidth P B L J x
  let Q := law o P
  let F := factor o A
  let y := rows o x
  let j : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding
  let R := fun i => F (j i)
  let z := fitZ L (fitDecay c κ) κ U
  have wn : 0 ≤ W := width_nn ..
  have gn : 0 ≤ upperIntersection F J s := measureReal_nonneg
  have zp : 0 ≤ z := zero_le_one.trans (fitZ_pos ..)
  have nn : 0 ≤ W * (z^J.card * upperIntersection F J s) := by positivity
  unfold fitBill
  dsimp only
  split_ifs with h sm
  · obtain ⟨hk,keep⟩ := h
    have k1 := (Finset.mem_Icc.mp hk).1
    have kf : ∀ l, y ∉ omittedColumn b (j l) :=
      fun l e => keep l ((omitted_iff o x (j l) _ _ _ _).mp e)
    have af : ∀ i l,(∑ r,R i r*R l r) = pop j Q i l := fun i l => factor_ok o fac (j i) (j l)
    have eq : width (fitV J.card B (L*√(logSize n p))) (pop j Q) j y = W := by
      rw [flip_width]
      unfold W fitBlockWidth
      rw [show fitV J.card B (L*√(logSize n p)) =
        6*(B+1)*L*(1+J.card)*√(logSize n p) by unfold fitV; ring]
      rfl
    have eh : 2 * (((1/κ)/κ) * ((J.card:ℝ)*|t|^2) + J.card) ≤
        J.card*(L*√(logSize n p))^2 := by
      rw [sq_abs]
      linarith only [mul_le_mul_of_nonneg_left eH (Nat.cast_nonneg J.card)]
    have r := fit_unsmoothed (rotated o P data) wgt bn kp up cp gap j R af y t ap m1
      (same_exception o x good) hk kf ru small₁ small₂ (flatCut t) (fun _ => le_rfl)
      hH sh eh (eq.le.trans sm)
    have pr := population_intersection_precision Q (rotated o P data) kp up F (factor_ok o fac) J t
    letI : IsProbabilityMeasure (WildCountSupport.PopulationAssembly.standardArray p) := Measure.pi.instIsProbabilityMeasure _
    have gm : upperIntersection F J t ≤ upperIntersection F J s :=
      measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
    have pu : 0 ≤ upperIntersection F J t := measureReal_nonneg
    have bb : fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ J.card *
        W * upperIntersection F J t ≤ W*(z^J.card*upperIntersection F J s) := by
      refine (mul_le_mul (mul_le_mul_of_nonneg_right (fitZ_ge L (fitDecay c κ) κ U k1).2 wn)
        gm pu (by positivity)).trans_eq ?_
      unfold z;ring
    apply max_le nn
    rw [pr] at bb
    have ew : width (6*(B+1)*L*(1+J.card)*√(logSize n p)) (pop j Q) j y = W :=
      flip_width o j x P _
    rw [ew] at r
    exact (sub_le_iff_le_add.mpr r).trans bb
  · have k1 := (Finset.mem_Icc.mp h.1).1
    have zb : 16 ≤ z^J.card := (fitZ_ge L (fitDecay c κ) κ U k1).1
    have wb : 1 ≤ W*z^J.card := by
      have low : 1/16 ≤ W := le_of_not_ge sm
      exact (by norm_num : (1:ℝ) ≤ 1/16*16).trans
        (mul_le_mul low zb (by norm_num) wn)
    rw [←mul_assoc]
    exact le_mul_of_one_le_left gn wb
  · exact nn

theorem fit_ledger [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (m1 : 1 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (st : s ≤ t) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)
    :
    fitLedger ν P A B L (fitDecay c κ) m b s t x ≤
      allWidth n P A s (fitZ L (fitDecay c κ) κ U) (6*(B+1)*L) x := by
  let z := fitZ L (fitDecay c κ) κ U
  apply sum_le_sum
  intro J _
  change _ ≤ weight A s z J * fitBlockWidth P B L J x
  rw [mul_comm, weight,←avg_mul]
  apply avg_le
  intro o
  have q := fit_bill data wgt bn kp up cp gap A fac x ap m1 good ru small₁ small₂
    st hH sh eH J o
  refine (mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (2:ℝ)^J.card)).trans_eq ?_
  unfold z; rw [mul_pow]; ring


open SelfNormalized.WildCube (Parameters Data curve)

theorem fit_crossing {η β u γ b m : ℝ}
    (h : Parameters ν B η β M κ U u γ) (bp : 0 < b) (bu : b ≤ 1) (m1 : 1 ≤ m)
    (L : ℝ) :
    ∃ a K : ℝ, 0 < a ∧ 0 < K ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
      (A : Matrix (Fin p) (Fin p) ℝ),
    Data 1 M κ U u γ n P →
    (∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j) →
    ∀s : ℝ,curve A s ∈ Icc η (1-η) →
    ∃ E : Set (Rows n p), (sample P n).real E ≤ K * rate n p^2 ∧
    ∀ x ∉ E, ∀ t : ℝ, s ≤ t → 1 ≤ L*√(logSize n p) → |t| ≤ L*√(logSize n p) →
      2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2 →
      fitLedger ν P A B L a m b s t x < FineStrip.boundary s x := by
  have w := h.weights
  have wt : weightClass ν B := ⟨w.2.2.1,w.2.2.2.1,w.2.1⟩
  have bn : 0 ≤ B := by
    obtain ⟨x,hx⟩ := w.2.1.exists
    exact (abs_nonneg _).trans hx
  obtain ⟨d,dp,g⟩ := gap_of_density w.1
  obtain ⟨R,S,δ,rp,sp,tp,_,ex⟩ := band_exception (M:=M) (K:=U) h.lower bp bu bn (le_refl 0)
  let a := fitDecay d κ
  let z := fitZ L a κ U
  let V := 6*(B+1)*L
  have ap : 0 < a := fit_decay_pos dp h.lower
  have zn : 0 ≤ z := zero_le_one.trans (fitZ_pos ..)
  obtain ⟨F,fp,cc⟩ := cost_all h zn V
  let a₁ := (26*m)*4*(retFreqScale R B)^2 * uniformOrderConstant
  let a₂ := (4*L^2)*4*(retFreqScale R B)^2 * uniformOrderConstant
  have p1 : 0 < a₁+1 := by unfold a₁ uniformOrderConstant; positivity
  have p2 : 0 < a₂+1 := by unfold a₂ uniformOrderConstant; positivity
  let ε := min (min δ 1) (min (a/(a₁+1)) (1/(a₂+1)))
  have ep : 0 < ε := lt_min (lt_min tp zero_lt_one) (lt_min (div_pos ap p1) (one_div_pos.mpr p2))
  refine ⟨a,S+F+1/ε^2,ap,by positivity,?_⟩
  intro n p _ _ P A data fac s central
  by_cases sm : rate n p ≤ ε
  · obtain ⟨⟨su,ru⟩,u₁,u₂⟩ := show (rate n p ≤ δ ∧ rate n p ≤ 1) ∧
        rate n p ≤ a/(a₁+1) ∧ rate n p ≤ 1/(a₂+1) from by
      simpa only [ε, le_min_iff] using sm
    have rn : 0 ≤ rate n p := by have hh := logSize_ge_one n p;rw [rate_sqrt_form];positivity
    have h₁ : a₁*rate n p ≤ a := by linarith only [(le_div_iff₀ p1).mp u₁,rn]
    have h₂ : a₂*rate n p ≤ 1 := by linarith only [(le_div_iff₀ p2).mp u₂,rn]
    let E := originalLinearBandBad (n:=n) (p:=p) M κ B b R 0
    let Z : Set (Rows n p) := {x | FineStrip.boundary s x ≤ allWidth n P A s z V x}
    have e := (measureReal_union_le (μ:=sample P n) E Z).trans
      (add_le_add (ex n p P (Move.design data) su) (cc n p P A data fac s central))
    rw [←add_mul] at e
    refine ⟨E∪Z,e.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (by positivity)) (sq_nonneg _)),?_⟩
    intro x hx t st hH sh eH
    have q := fit_ledger (Move.design data) wt bn h.lower (h.lower.trans_le h.ordered)
      dp g A fac x rp m1 (b:=b) (fun he => hx (Or.inl he)) ru h₁ h₂ st hH sh eH
    exact q.trans_lt (not_le.mp (show ¬FineStrip.boundary s x ≤ allWidth n P A s z V x
      from fun i => hx (Or.inr i)))
  · refine ⟨Set.univ,?_,fun x hx => False.elim (hx (Set.mem_univ x))⟩
    rw [measureReal_univ_eq_one]
    have e := pow_le_pow_left₀ ep.le (le_of_not_ge sm) 2
    have f : 1 ≤ 1/ε^2*rate n p^2 := by
      rw [one_div,inv_mul_eq_div];exact (one_le_div (by positivity)).mpr e
    exact f.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (sq_nonneg _))

end OrdinaryWildThreeHalves.EvenFit
end
