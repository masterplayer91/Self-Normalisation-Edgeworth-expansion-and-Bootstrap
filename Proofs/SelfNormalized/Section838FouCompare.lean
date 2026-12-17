import SelfNormalized.Section838FouRemove
import SelfNormalized.Section838FouGap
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
/-- After unsmoothing, it suffices to estimate the smoothed signed
difference at the one scheduled bandwidth. No raw-law hypothesis is needed. -/
theorem tangent_compare_smoothed [NeZero n] [NeZero p] (law : dataClass P M κ K)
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
    (wt : boundedWeights ν B) (ht : |τ| ≤ h₀)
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
    (∀ v : NNReal, v ≠ 0 → (v:ℝ)=R^4 →
      (∀ i l, (∑ w,A₀ i w*A₀ l w) = EvenFit.pop j P i l) →
      EvenFit.Geometry (centeredDesign j y) univ B T (κ/8) →
      0 < T → 0 < R^4 → 0 < R → (∀ i, |q i| ≤ h₀) → 1 ≤ h₁ →
      |τ| ≤ h₁ → |τ| ≤ T/2 →
      2*(((1/κ)/κ)*((J.card:ℝ)*h₀^2)+J.card) ≤ J.card*h₁^2 →
      2*(((1/κ)/κ)*((J.card:ℝ)*h₀^2)+J.card) ≤ (T/2)^2 →
      W ≤ 1/16 → Q ≤ 1/16 →
      |smoothed P F j y τ σ β ν v q - model P F j y τ σ β ν A₀ v q| ≤
        EvenFit.fitPrice J.card (R^4) h₁ (allowance P F j y σ β B V)
          (exp (-2)*c) κ T K * massAt P J q) →
    |(Base.sample ν n).real (tangentSet y (impulse w l α x) τ z J) -
       approximation P F j y τ σ β ν A₀ q| ≤
       (∑ i ∈ J,d i)*cover (padded F t) base J := by
  intro d j T V W Q R price base q A₀ h₁ raw
  obtain ⟨one,inside,inside',height,height'⟩ :=
    contour_height J.card dd kp h0 ht ap ah ag ab
  obtain ⟨geo,ws,qs,total⟩ := refit_price w law kp bn dd good fit cn cov size cap ln hl large
    ow sn paid rb tiny lo ld aa de cp h lr fac up wt inside big q low ne ok
  have fp (i u) : (∑ v,A₀ i v*A₀ u v) = EvenFit.pop j P i u := fac (j i) (j u)
  have rp : 0 < R := exp_pos _
  have tp : 0 < T := by
    have a0 := zero_lt_one.trans_le ap
    have r0 : 0 < r := lt_of_lt_of_le (by positivity) ab
    have d0 := zero_lt_one.trans_le dd
    unfold T
    positivity
  rw [← actual_eq w h]
  let v : NNReal := ⟨R^4,(pow_pos rp 4).le⟩
  have hv : v ≠ 0 := ne_of_gt (show 0 < R^4 from pow_pos rp _)
  have a₀ := remove_smoothing P F j y τ σ β law wt kp cp gap A₀ fp geo tp inside' q rp hv
  have b₀ := raw v hv rfl fp geo tp (pow_pos rp _) rp high one inside inside' height height' ws qs
  exact a₀.trans ((add_le_add_right b₀ _).trans total)

#print axioms tangent_compare_smoothed
end OrdinaryWildThreeHalves.Calibration.Endpoints
