import SelfNormalized.Section837Mass
import SelfNormalized.Section837Cost
import SelfNormalized.Section837Density
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
open EvenFit.One.Refit (polyCost)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {x y : Rows n p} {J : Finset (Fin p)}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {α b l : ℝ} {ω : Fin p → ℝ}

variable {F : Matrix (Fin p) (Fin p) ℝ} {c a Z Y v : ℝ}
variable {ν : ProbabilityMeasure ℝ} {τ : ℝ}
/-- The numerical Fourier and unsmoothing budget without a density
norm or Gaussian probability assumption, for either threshold. -/
theorem admitted_price [NeZero n] [NeZero p] (law : dataClass P M κ K)
    (kp : 0 < κ) (bn : 0 ≤ B) (dd : 1 ≤ D)
    (good : x ∉ originalBad M D) (fit : admissibleFit x y D B)
    (cn : 0 ≤ C) (cov : ∀ j t,D^2*(crossTotal (centered y) j t/n-correl P j t)^2 ≤
      C*(colRisk D x j+colRisk D x t))
    (size : (1+2*B)^4*r^4*(16+256*B^4) ≤ H) (cap : 8*C ≤ κ^2*H)
    (ln : 0 ≤ L) (hl : 1 ≤ H) (large : 16*blockCost B C L A ≤ H)
    (ow : ∀ j,tensorWeight w j ≤ ω j)
    (sn : 0 ≤ s) (paid : bill (D^3/n) s (D^3/(n:ℝ)^2) ω x ≤ b)
    (rb : D^3/n ≤ b) (tiny : 16*b ≤ 1)
    (lo : 0 ≤ l) (ld : l ≤ D) (aa : α^2*l ≤ A)
    (de : D = logSize n p) (cp : 0 < c)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j) (up : 0 < K)
    (wt : boundedWeights ν B) (ht : |τ| ≤ a*√D)
    (big : 24*shrinkPower (exponent κ B A a) ≤ EvenFit.fitDecay c κ*r^2)
    (q : Fin J.card → ℝ) (low : ∀ i,t ≤ q i)
    (ne : J.Nonempty)
    (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J) :
    let d := feeCol (D^3/(n:ℝ)^2) b x
    let j := ordered J
    let T := r*(1+J.card)*√D
    let V := L*(1+J.card)*√D
    let W := EvenFit.width V (EvenFit.pop j P) j y
    let Q := freq J y V (markSum w B l α x)
    let R := band (shrinkPower (exponent κ B A a)) D J.card
    let v := densityNorm w P F ν x y J l α τ
    let Y := massAt P J q
    let price := 4*exp 1*blockCost B C L A
    let base := inverseBase K κ c (a^2) price 1
    EvenFit.Geometry (centeredDesign j y) univ B T (κ/8) ∧
    W ≤ 1/16 ∧ Q ≤ 1/16 ∧
    EvenFit.fitPrice J.card (R^4) (a*√D) (4*exp 1*(Q+W)) c κ T K * Y +
      removePrice J.card (EvenFit.fitDecay c κ) T R (R^4) v ≤
        (∑ i ∈ J,d i)*cover (padded F t) base J := by
  intro d j T V W Q R v Y price base
  obtain ⟨geo,total,ws,qs⟩ := retained_block w law kp bn dd good fit cn cov
    size cap ln hl large ow sn paid rb tiny lo ld aa ne ok
  refine ⟨geo,ws,qs,?_⟩
  have dp := zero_lt_one.trans_le dd
  have an := (mul_nonneg (sq_nonneg α) lo).trans aa
  have kl : 0 ≤ EvenFit.K := by unfold EvenFit.K tangentTaylorConstant;positivity
  have pp := EvenFit.One.Refit.price_pos
  have pc : 0 ≤ price := by
    unfold price blockCost jointCost wConst Gate.price cellCoef fourthFactor rawCoef
      centerCoef markCharge
    positivity
  have wn : 0 ≤ W := by
    unfold W j
    rw [width_eq]
    unfold width blockPower rowFourth gramSquare meanSquare
    positivity
  have qn : 0 ≤ Q := by
    unfold Q freq markSum blockFourth;positivity
  have dom (i) : D^3/n ≤ d i :=
    rb.trans (le_add_of_nonneg_left (by unfold rowFourth;positivity))
  have avail : 4*exp 1*(Q+W) ≤ price*(1+(J.card:ℝ))^9*(∑ i ∈ J,d i) := by
    rw [add_comm Q W]
    exact (mul_le_mul_of_nonneg_left total (show 0 ≤ 4*exp 1 by positivity)).trans_eq
      (by unfold price d;ring)
  have dens := (density_norm w law fac kp wt bn fit de ht hl ow sn paid rb tiny lo ld aa ok).2
  have vn : 0 ≤ v := sqrt_nonneg _
  obtain ⟨yn,ym⟩ := gaussian_mono law kp up fac q low
  have g : Y ≤ joint (padded F t) J :=
    ym.trans ((le_add_of_nonneg_right (by unfold reserve;positivity)).trans (padded_joint F t J))
  have fl : exp (-1*J.card*D) ≤ joint (padded F t) J := by
    rw [de];exact padded_floor (n:=n) F t J
  have size' : exp (-D) ≤ ∑ i ∈ J,d i := by
    obtain ⟨i,hi⟩ := ne
    have r1 : exp (-D) ≤ D^3/n := by rw [de];exact exp_size
    exact r1.trans ((dom i).trans (single_le_sum (f:=d)
      (fun j _ => (by positivity : 0 ≤ D^3/n).trans (dom j)) hi))
  have en := (by norm_num : (0:ℝ) ≤ 2).trans (exponent_lb kp an bn a).1
  exact polynomial_price (card_pos.mpr ne) dp.le en big cp kp (by positivity)
    (sq_nonneg a) (by rw [mul_pow a (√D),sq_sqrt dp.le]) K pc avail fl size' vn dens yn g
#print axioms admitted_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
