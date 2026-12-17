import SelfNormalized.Section836Normalize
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

def blockCost (B C L A : ℝ) :=
  jointCost EvenFit.K EvenFit.One.Refit.price L (cellCoef B C (markCharge B A))

def markSum (B l α : ℝ) (x : Rows n p) :=
  ∑ i,polyCost B ((α:ℂ)*(markQuad w l x i:ℂ)) ((α:ℂ)*(markCube w l x i:ℂ)) ^2

def freq (J : Finset (Fin p)) (y : Rows n p) (V Z : ℝ) :=
  (3*EvenFit.One.Refit.price+18*(V^2*(2*J.card)))*
    (8*(V^4*(16*J.card*blockFourth (ordered J) y/n)+V^2*Z))

/-- Geometry, width and mark test on the full ordered block.
L controls the vertical radius and r the Fourier cutoff. -/
theorem retained_block [NeZero n] (law : dataClass P M κ K)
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
    (ne : J.Nonempty)
    (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J) :
    let d := feeCol (D^3/(n:ℝ)^2) b x
    let j := ordered J
    let T := r*(1+J.card)*√D
    let V := L*(1+J.card)*√D
    let W := EvenFit.width V (EvenFit.pop j P) j y
    let Q := freq J y V (markSum w B l α x)
    EvenFit.Geometry (centeredDesign j y) univ B T (κ/8) ∧
    W+Q ≤ blockCost B C L A*(1+J.card)^9*(∑ i ∈ J,d i) ∧
    W ≤ 1/16 ∧ Q ≤ 1/16 := by
  intro d j T V W Q
  have dp := zero_lt_one.trans_le dd
  have dom (i) : colRisk D x i ≤ d i := by
    unfold colRisk d feeCol
    linarith only [rb]
  have bd (i) : b ≤ d i := le_add_of_nonneg_left (by unfold rowFourth;positivity)
  refine ⟨full_geometry law kp bn dd cn size cap fit.fits cov j ?_,?_⟩
  · intro i
    have a : j i ∈ J := orderEmbOfFin_mem J rfl i
    exact (mul_le_mul_of_nonneg_left (dom _) (by have := zero_le_one.trans hl;positivity)).trans
      (ok _ a)
  have z := marks w (B:=B) dd sn ow paid tiny lo ld aa
  have an := (mul_nonneg (sq_nonneg α) lo).trans aa
  have ec : 0 ≤ EvenFit.K := by unfold EvenFit.K tangentTaylorConstant;positivity
  have r1 := retained_tests dd good fit cn cov dom bd
    (by unfold markCharge;positivity : 0 ≤ markCharge B A)
    (by positivity) z ec EvenFit.One.Refit.price_pos.le ln hl large ne ok
  have a : W = width J.card EvenFit.K V (blockPower y J) n
      (gramSquare P y J) (meanSquare y J) := width_eq P J y V
  have h : Q = Gate.fee J.card EvenFit.One.Refit.price V (blockPower y J) n
      (∑ i,markRadius w B l α x i ^2) := by
    unfold Q freq markSum
    rw [mark_eq,block_four]
    rfl
  rw [a,h]
  exact r1
#print axioms retained_block
end OrdinaryWildThreeHalves.Calibration.Endpoints
