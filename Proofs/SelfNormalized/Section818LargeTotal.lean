import SelfNormalized.Section818LargeSlack
import SelfNormalized.Section818LargeBill
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open scoped Classical in
def largeFullBlock (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (b t : ℝ)
    (x : Rows n p) (J : Finset (Fin p)) (o : Orient p) : ℝ :=
  let j := coreIndex J
  let Q := law o P
  let F := factor o A
  let R := fun i => F (j i)
  let y := rows o x
  if J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧ (∀ l, x ∉ omittedColumn b (j l)) then
      |fitRawOrthant ν j y t (flatCut t) - signedRawOrthant Q R j y t (flatCut t)|
  else 0

def largeFull (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (b t : ℝ) (x : Rows n p) :=
  ∑ J : Finset (Fin p), avg (fun o => (2:ℝ)^J.card*largeFullBlock ν P A b t x J o)


theorem large_full_bound [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (mh : 20 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (st : s ≤ t) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)

    {α:ℝ} (a1 : 1≤α) (rc:AllCaps ν P b t L α x) (bp:0<b) (bu:b≤1)
    (tn:|t|≤n) :
    2 * largeFull ν P A b t x ≤
      allWidth n P A s (2*boundZ L (fitDecay c κ) κ U α) (6*(B+1)*L) x +
      2 * fitNoiseConst (fitDecay c κ) κ * exp 1 * rate n p^2 := by
  classical
  let a := fitDecay c κ
  let z := boundZ L a κ U α
  let D := logSize n p
  let K := 2*fitNoiseConst a κ*rate n p^2
  let price (J : Finset (Fin p)) := K*((2:ℝ)^J.card*(exp D^J.card)⁻¹)
  have kn : 0 ≤ K := by have := fit_noise_const_nn a κ; unfold K; positivity
  have sumP : (∑ J, price J) ≤ 2*fitNoiseConst a κ*exp 1*rate n p^2 := by
    unfold price
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left fit_subset_sum kn).trans_eq (by unfold K;ring)
  refine le_trans ?_ (add_le_add_left sumP _)
  rw [largeFull,mul_sum,allWidth,←sum_add_distrib]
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
  have zp : 0 ≤ z := zero_le_one.trans (boundZ_pos a1)
  have pn : 0 ≤ price J := by unfold price; positivity
  have nn : 0 ≤ W * ((2*(2*z))^J.card * G) + price J := by positivity
  have m1 : 1 ≤ m := by linarith
  have term := large_bill data wgt bn kp up cp gap A fac x ap m1 good ru small₁ small₂
    st hH sh eH J o a1 rc
  by_cases h : J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧
      (∀ l,x ∉ omittedColumn b (coreIndex J l))
  · have k1 := (Finset.mem_Icc.mp h.1).1
    have q : 2 * ((2:ℝ)^J.card * largeBill ν P A a m b t x J o) ≤
        W * ((2*(2*z))^J.card * G) := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left term
        (by positivity : 0 ≤ (2:ℝ)^J.card)) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      have d : 2 ≤ (2:ℝ)^J.card := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) k1
      change 2 * ((2:ℝ)^J.card * (W * (z^J.card * G))) ≤ _
      exact (mul_le_mul_of_nonneg_right d (by positivity)).trans_eq (by simp only [mul_pow]; ring)
    refine le_trans ?_ (add_le_add_right q (price J))
    unfold largeFullBlock largeBill
    dsimp only
    rw [if_pos h,if_pos h]
    · have af : ∀ i l,(∑ r,R i r*R l r) = pop j Q i l := fun i l => factor_ok o fac (j i) (j l)
      have kf : ∀ l,y ∉ omittedColumn b (j l) :=
        fun l e=>h.2 l ((omitted_iff o x (j l) _ _ _ _).mp e)
      have cap := large_norm (rotated o P data) kp up R j af y bp bu kf tn
      have slim := large_noise_slack (a:=a) (n:=n) mh (sqrt_nonneg _) cap k1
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
  · unfold largeFullBlock
    dsimp only
    rw [if_neg h,mul_zero,mul_zero]
    exact nn


end OrdinaryWildThreeHalves.EvenFit
end
