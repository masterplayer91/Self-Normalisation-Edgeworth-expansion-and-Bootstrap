import SelfNormalized.Section839TailFouInversion
import SelfNormalized.Section838FouCompare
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

variable {h₀ C₀ : ℝ} {z : Fin p → ℝ}
/-- Relative local expansion for the actual tilted fit.  Both signs of
the threshold perturbation use the same result. -/
theorem tangent_compare_relative [NeZero n] [NeZero p] (law : dataClass P M κ K)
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
    (de : D = logSize n p) (cp : 0 < c) (gap : Gap3 ν c)
    (h : ResponseMatch w P F x y σ l α β) (lr : L = 6*(B+1)*a)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j) (up : 0 < K)
    (wt : boundedWeights ν B) (mm : (∫ z,z^3 ∂(ν:Measure ℝ))=1) (ht : |τ| ≤ h₀)
    (h0 : h₀^2 ≤ C₀*D) (ap : 1 ≤ a) (ah : C₀ ≤ a^2)
    (ag : 2*((1/κ)/κ*C₀+1) ≤ a^2) (ab : 2*a ≤ r)
    (big : 24*shrinkPower (exponent κ B A a) ≤ EvenFit.fitDecay (exp (-2)*c) κ*r^2)
    (low : ∀ i,t ≤ shifted J τ z i) (high : ∀ i,|shifted J τ z i| ≤ h₀)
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
    let q := shifted J τ z
    let A₀ := fun i => F (j i)
    let h₁ := a*√D
    |(Base.sample ν n).real (tangentSet y (impulse w l α x) τ z J) -
       approximation P F j y τ σ β ν A₀ q| ≤
       (∑ i ∈ J,d i)*cover (padded F t) base J := by
  intro d j T V W Q R price base q A₀ h₁
  apply tangent_compare_smoothed w law kp bn dd good fit cn cov size cap ln hl large
    ow sn paid rb tiny lo ld aa de cp gap h lr fac up wt ht h0 ap ah ag ab big low high ne ok
  intro v hv vv fp geo tp _ _ bound one inside inside' height height' ws qs
  rw [←vv]
  exact conditional_orthant P F j y τ σ β law wt bn mm kp up cp gap A₀ fp geo tp hv q
    bound one inside inside' height height' ws qs

#print axioms tangent_compare_relative
end OrdinaryWildThreeHalves.Calibration.Endpoints
