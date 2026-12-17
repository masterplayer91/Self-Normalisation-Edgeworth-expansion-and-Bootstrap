import SelfNormalized.Section837Fee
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

open EvenFit.One.Refit
variable {β σ : ℝ}

theorem refit_price [NeZero n] [NeZero p] (law : dataClass P M κ K)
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
    (h : ResponseMatch w P F x y σ l α β) (lr : L = 6*(B+1)*a)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j) (up : 0 < K)
    (wt : boundedWeights ν B) (ht : |τ| ≤ a*√D)
    (big : 24*shrinkPower (exponent κ B A a) ≤ EvenFit.fitDecay (exp (-2)*c) κ*r^2)
    (q : Fin J.card → ℝ) (low : ∀ i,t ≤ q i)
    (ne : J.Nonempty)
    (ok : admissible (schedule H 10) (feeCol (D^3/(n:ℝ)^2) b x) J) :
    let d := feeCol (D^3/(n:ℝ)^2) b x
    let j := ordered J
    let T := r*(1+J.card)*√D
    let V := EvenFit.fitV J.card B (a*√D)
    let W := EvenFit.width V (EvenFit.pop j P) j y
    let Q := frequencyFee (B:=B) P F y σ β j V
    let R := band (shrinkPower (exponent κ B A a)) D J.card
    let price := 4*exp 1*blockCost B C L A
    let base := inverseBase K κ (exp (-2)*c) (a^2) price 1
    EvenFit.Geometry (centeredDesign j y) univ B T (κ/8) ∧
    W ≤ 1/16 ∧ Q ≤ 1/16 ∧
    EvenFit.fitPrice J.card (R^4) (a*√D) (allowance P F j y σ β B V)
        (exp (-2)*c) κ T K * massAt P J q +
      smoothingCost P F j y τ σ β ν (fun i => F (j i)) c κ T R (R^4) ≤
        (∑ i ∈ J,d i)*cover (padded F t) base J := by
  intro d j T V W Q R price base
  have v : V = L*(1+J.card)*√D := by unfold V EvenFit.fitV;rw [lr];ring
  unfold W Q j
  rw [allowance_eq w h,frequencyFee_eq w h,smoothing_eq w h,v]
  exact admitted_price w law kp bn dd good fit cn cov size cap ln hl large ow sn paid rb tiny
    lo ld aa de (mul_pos (exp_pos (-2)) cp) fac up wt ht big q low ne ok

#print axioms refit_price
end OrdinaryWildThreeHalves.Calibration.Endpoints
