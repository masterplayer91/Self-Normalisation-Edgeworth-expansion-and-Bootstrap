import SelfNormalized.Section818LargeSigned
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
def AllCaps (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p)) (b t L α:ℝ)
    (x : Rows n p):Prop :=
  ∀ (J:Finset (Fin p)) (o:Orient p), J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) →
    (∀ l, x ∉ omittedColumn b (coreIndex J l)) →
    RealCap ν (law o P) (coreIndex J) (rows o x) t (L*√(logSize n p)) α

def boundZ (L a κ U α:ℝ) := fitZ L a κ U * (49*α)
theorem boundZ_pos {L a κ U α:ℝ} (a1:1≤α) : 1 ≤ boundZ L a κ U α :=
  one_le_mul_of_one_le_of_one_le (fitZ_pos ..) (by linarith)

open scoped Classical in
def largeBill (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p))
    (A : Matrix (Fin p) (Fin p) ℝ) (a m b t : ℝ)
    (x : Rows n p) (J : Finset (Fin p)) (o : Orient p) : ℝ :=
  let j := coreIndex J
  let Q := law o P
  let F := factor o A
  let R := fun i => F (j i)
  let y := rows o x
  if J.card ∈ Finset.Icc 1 (truncOrder (rate n p)) ∧ (∀ l, x ∉ omittedColumn b (j l)) then
      max 0 (|fitRawOrthant ν j y t (flatCut t) - signedRawOrthant Q R j y t (flatCut t)| -
        fitNoise J.card a (fitSignedNorm Q R j y t) (m*J.card*logSize n p))
  else 0

theorem large_bill [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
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
    (J : Finset (Fin p)) (o : Orient p) {α : ℝ} (a1 : 1≤α)
    (rc: AllCaps ν P b t L α x) :
    largeBill ν P A (fitDecay c κ) m b t x J o ≤
      fitBlockWidth P B L J x * (boundZ L (fitDecay c κ) κ U α ^ J.card *
        upperIntersection (factor o A) J s) := by
  classical
  let W := fitBlockWidth P B L J x
  let Q := law o P
  let F := factor o A
  let y := rows o x
  let j : Fin J.card ↪ Fin p := (J.orderEmbOfFin rfl).toEmbedding
  let R := fun i => F (j i)
  let z := boundZ L (fitDecay c κ) κ U α
  have wn : 0 ≤ W := width_nn ..
  have gn : 0 ≤ upperIntersection F J s := measureReal_nonneg
  have zp : 0 ≤ z := zero_le_one.trans (boundZ_pos a1)
  have nn : 0 ≤ W * (z^J.card * upperIntersection F J s) := by positivity
  unfold largeBill
  dsimp only
  split_ifs with h
  · obtain ⟨hk,keep⟩ := h
    have k1 := (Finset.mem_Icc.mp hk).1
    have kf : ∀ l, y ∉ omittedColumn b (j l) :=
      fun l e => keep l ((omitted_iff o x (j l) _ _ _ _).mp e)
    have af : ∀ i l,(∑ r,R i r*R l r) = pop j Q i l := fun i l => factor_ok o fac (j i) (j l)
    have eh : 2 * (((1/κ)/κ) * ((J.card:ℝ)*|t|^2) + J.card) ≤
        J.card*(L*√(logSize n p))^2 := by
      rw [sq_abs]
      linarith only [mul_le_mul_of_nonneg_left eH (Nat.cast_nonneg J.card)]
    have r := large_unsmoothed (rotated o P data) wgt bn kp up cp gap j R af y t ap m1
      (same_exception o x good) hk kf ru small₁ small₂ (flatCut t) (fun _ => le_rfl)
      hH sh eh a1 (rc J o hk keep)
    have pr := population_intersection_precision Q (rotated o P data) kp up F (factor_ok o fac) J t
    letI : IsProbabilityMeasure (WildCountSupport.PopulationAssembly.standardArray p) := Measure.pi.instIsProbabilityMeasure _
    have gm : upperIntersection F J t ≤ upperIntersection F J s :=
      measureReal_mono (fun _ hx i hi => st.trans_lt (hx i hi)) (measure_ne_top _ _)
    have pu : 0 ≤ upperIntersection F J t := measureReal_nonneg
    have bb : fitMult (fitDecay c κ) * fitBasis L (fitDecay c κ) κ U ^ J.card *
        (49*α^J.card*W) * upperIntersection F J t ≤ W*(z^J.card*upperIntersection F J s) := by
      have l : 49 ≤ (49:ℝ)^J.card := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤49) k1
      have r := mul_le_mul (fitZ_ge L (fitDecay c κ) κ U k1).2
        (mul_le_mul_of_nonneg_right l (pow_nonneg (zero_le_one.trans a1) J.card))
        (by have := zero_le_one.trans a1;positivity) (by have := zero_le_one.trans (fitZ_pos L (fitDecay c κ) κ U);positivity)
      apply le_trans _ (le_of_eq (by unfold z boundZ; rw [mul_pow, mul_pow];ring :
        fitZ L (fitDecay c κ) κ U ^ J.card * (49^J.card * α^J.card) * W * upperIntersection F J s =
          W*(z^J.card*upperIntersection F J s)))
      exact le_trans (le_of_eq (by ring)) (mul_le_mul (mul_le_mul_of_nonneg_right r wn) gm pu
        (by have e:=zero_le_one.trans a1;have e':=zero_le_one.trans (fitZ_pos L (fitDecay c κ) κ U);positivity))
    apply max_le nn
    rw [pr] at bb
    have ew : width (6*(B+1)*L*(1+J.card)*√(logSize n p)) (pop j Q) j y = W :=
      flip_width o j x P _
    rw [ew] at r
    exact (sub_le_iff_le_add.mpr r).trans bb
  · exact nn

end OrdinaryWildThreeHalves.EvenFit
end
