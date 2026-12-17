import SelfNormalized.Section819OneWeights
import SelfNormalized.Section819OneReal
import SelfNormalized.Section819CubicLarge
import SelfNormalized.Section819CubicSlack
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def boundZ (L a κ U α:ℝ) := fitZ L a κ U * (100*α)
theorem boundZ_pos {L a κ U α:ℝ} (a1:1≤α) : 1 ≤ boundZ L a κ U α :=
  one_le_mul_of_one_le_of_one_le (fitZ_pos ..) (by linarith)


theorem large_full_bound [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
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

    {Q:ℝ} (qn:0≤Q) (g:GoodMid P b Q x) (bp:0<b) (bu:b≤1)
    (tn:|t|≤n) :
    largeFull ν P A b t x ≤
      allWidth n P A s (boundZ L (fitDecay c κ) κ U (exp (realCost B L Q b))) (6*(B+1)*L) x +
      (cubicBase κ * fitNoiseConst (fitDecay c κ) κ) * exp 1 * rate n p^2 := by
  classical
  let a := fitDecay c κ
  let α:=exp (realCost B L Q b)
  have ln:0≤L:=nonneg_of_mul_nonneg_left (zero_le_one.trans hH)
    (sqrt_pos.mpr (zero_lt_one.trans_le (logSize_ge_one n p)))
  have a1:1≤α:=cost_pos bn ln qn bp.le
  let z := boundZ L a κ U α
  let D := logSize n p
  let K := (cubicBase κ*fitNoiseConst a κ)*rate n p^2
  let price (J : Finset (Fin p)) := K*((2:ℝ)^J.card*(exp D^J.card)⁻¹)
  have kn : 0 ≤ K := by
    have := fit_noise_const_nn a κ
    have := zero_le_one.trans (cubicBase_one κ)
    unfold K; positivity
  have sumP : (∑ J, price J) ≤ (cubicBase κ*fitNoiseConst a κ)*exp 1*rate n p^2 := by
    unfold price
    rw [←mul_sum]
    exact (mul_le_mul_of_nonneg_left fit_subset_sum kn).trans_eq (by unfold K;ring)
  refine le_trans ?_ (add_le_add_left sumP _)
  rw [largeFull,allWidth,←sum_add_distrib]
  apply sum_le_sum
  intro J _
  let W:=fitBlockWidth P B L J x
  let j : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding
  let R := fun i => A (j i)
  have wn : 0 ≤ W := width_nn ..
  have zp : 0 ≤ z := zero_le_one.trans (boundZ_pos a1)
  have pn : 0 ≤ price J := by unfold price; positivity
  change largeFullBlock ν P A b t x J ≤ weight A s z J * W + price J
  rw [mul_comm (weight ..)]
  unfold largeFullBlock
  dsimp only
  split_ifs with h
  · obtain ⟨hk,keep⟩ := h
    have k1 := (Finset.mem_Icc.mp hk).1
    have ku := (Finset.mem_Icc.mp hk).2
    have af : ∀ i l,(∑ r,R i r*R l r) = pop j P i l := fun i l => fac (j i) (j l)
    have eh : 2 * (((1/κ)/κ)*((J.card:ℝ)*|t|^2)+J.card) ≤
        J.card*(L*√(logSize n p))^2 := by
      rw [sq_abs]
      linarith only [mul_le_mul_of_nonneg_left eH (Nat.cast_nonneg J.card)]
    have rc:=core_condition wgt bn data g bp qn (coreIndex J) keep k1 ku ru hH sh
    have bound := large_unsmoothed data wgt bn match3 kp up cp gap j R af x t ap (by linarith:1≤m)
      good hk keep ru small₁ small₂ (flatCut t) (fun _ => le_rfl) hH sh eh a1 rc
    have pr := population_intersection_precision P data kp up A fac J t
    letI : IsProbabilityMeasure (WildCountSupport.PopulationAssembly.standardArray p) := Measure.pi.instIsProbabilityMeasure _
    have gm : upperIntersection A J t ≤ upperIntersection A J s :=
      measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
    have pu : 0 ≤ upperIntersection A J t := measureReal_nonneg
    have bb : fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ J.card *
        (100*α^J.card*W) * upperIntersection A J t ≤ W*(z^J.card*upperIntersection A J s) := by
      have l : 100 ≤ (100:ℝ)^J.card := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤100) k1
      have r := mul_le_mul (fitZ_ge L (fitDecay c κ) κ U k1).2
        (mul_le_mul_of_nonneg_right l (pow_nonneg (zero_le_one.trans a1) J.card))
        (by have := zero_le_one.trans a1;positivity) (by have := zero_le_one.trans (fitZ_pos L (fitDecay c κ) κ U);positivity)
      apply le_trans _ (le_of_eq (by unfold z boundZ; rw [mul_pow, mul_pow];ring :
        fitZ L (fitDecay c κ) κ U ^ J.card * (100^J.card * α^J.card) * W * upperIntersection A J s =
          W*(z^J.card*upperIntersection A J s)))
      exact le_trans (le_of_eq (by ring)) (mul_le_mul (mul_le_mul_of_nonneg_right r wn) gm pu
        (by have e:=zero_le_one.trans a1;have e':=zero_le_one.trans (fitZ_pos L (fitDecay c κ) κ U);positivity))
    rw [pr] at bb
    have cap := large_norm data kp up R j af x bp bu keep tn
    have slim := large_noise_slack (a:=a) (n:=n) kp mh (sqrt_nonneg _) cap k1
      (Finset.card_le_univ J |>.trans_eq (Fintype.card_fin p))
    refine bound.trans (add_le_add (bb.trans (mul_le_mul_of_nonneg_left
      (weight_upper zp sn A J) wn)) (slim.trans ?_))
    change K*(exp D^J.card)⁻¹ ≤ _
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity)
      (one_le_pow₀ (by norm_num))) kn
  · exact add_nonneg (mul_nonneg wn (weight_nn zp A s J)) pn

end OrdinaryWildThreeHalves.EvenFit.One
