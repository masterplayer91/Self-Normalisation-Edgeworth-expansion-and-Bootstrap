import SelfNormalized.Section836Height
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
/-- On any admitted non-empty block, all rows pass and the numerical
RHS of the local unsmoothing inequality fits the sieve budget. The
density norm and Gaussian mass are explicit inputs. -/
theorem retained_price [NeZero n] [NeZero p] (law : dataClass P M κ K)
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
    (big : 96 ≤ EvenFit.fitDecay c κ*r^2)
    (zn : 0 ≤ Z) (vn : 0 ≤ v) (density : v ≤ Z^J.card)
    (mass : 0 ≤ Y) (mono : Y ≤ upperIntersection F J t)
    (ne : J.Nonempty)
    (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J) :
    let d := feeCol (D^3/(n:ℝ)^2) b x
    let j := ordered J
    let T := r*(1+J.card)*√D
    let V := L*(1+J.card)*√D
    let W := EvenFit.width V (EvenFit.pop j P) j y
    let Q := freq J y V (markSum w B l α x)
    let R := band 4 D J.card
    let price := 4*exp 1*blockCost B C L A
    let base := inverseBase K κ c (a^2) price Z
    EvenFit.Geometry (centeredDesign j y) univ B T (κ/8) ∧
    W ≤ 1/16 ∧ Q ≤ 1/16 ∧
    EvenFit.fitPrice J.card (R^4) (a*√D) (4*exp 1*(Q+W)) c κ T K * Y +
      removePrice J.card (EvenFit.fitDecay c κ) T R (R^4) v ≤
        (∑ i ∈ J,d i)*cover (padded F t) base J := by
  intro d j T V W Q R price base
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
  exact block_price ne de dom big cp kp (by positivity) (sq_nonneg a)
    (by rw [mul_pow a (√D),sq_sqrt dp.le]) K pc avail zn vn density mass mono
#print axioms retained_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
