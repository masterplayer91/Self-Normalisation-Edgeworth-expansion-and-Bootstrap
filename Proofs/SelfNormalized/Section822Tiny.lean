import SelfNormalized.Section822TinyMotion
import SelfNormalized.Section822TinyTilt
import SelfNormalized.Section822TinyTail
import SelfNormalized.Section822TinyRate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open Section813 Motion
set_option maxHeartbeats 2400000
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
variable {n p k:ℕ} {a L W u r b ρ κ U s:ℝ}

open Tiny

/-- A single rate cutoff enforces the smoothing, shift, fit,
contour, and price inequalities uniformly over the retained orders. -/
theorem tiny_fields {a L W u r b ρ κ U:ℝ} (ap:0<a) (ln:0≤L) (w1:1≤W)
    (up:0<u) (rp:0<r) (ur:u*r≤1/16) (bp:0<b) (rn:0≤ρ) (ru:ρ<1) (kp:0<κ) (Up:0<U) :
    ∃ δ:ℝ, 0<δ ∧ ∀ (n p k:ℕ) [NeZero n] [NeZero p],
    1≤k → k≤truncOrder (rate n p) → rate n p ≤ δ → ∀s:ℝ, |s|≤W*√(logSize n p) →
    2*step n p k L ρ≤(1+|s|)/2 ∧
    movement k κ U s (step n p k L ρ)≤1 ∧
    2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n ∧
    26*k*logSize n p≤a*n ∧
    (jitterV n p k L ρ:ℝ)*contourSize k κ ((W+1)*√(logSize n p)) ≤ 2 ∧
    (k+1)*exp (u*(k+1)*r)*u^2*(rate n p)^2*L≤logSize n p:=by
  have wn:=zero_le_one.trans w1
  have cp:0<cushion (slack ρ):=by unfold cushion;linarith only [(slack_range rn ru).2]
  have wc:0≤widthCoeff L ρ:=sqrt_nonneg _
  have mc:0≤moveCoeff κ U W L ρ:=by unfold moveCoeff; positivity
  have tc:0≤tiltCoeff L ρ κ W:=by unfold tiltCoeff; positivity
  obtain ⟨d₁,p₁,h₁⟩:=budget_small (by positivity:0≤4*widthCoeff L ρ) 2
  obtain ⟨d₂,p₂,h₂⟩:=budget_small mc 3
  obtain ⟨d₃,p₃,h₃⟩:=budget_small (by positivity:0≤2*b*(1+L)/cushion (slack ρ)) 1
  obtain ⟨d₄,p₄,h₄⟩:=budget_small (by positivity:0≤26/a) 1
  obtain ⟨d₅,p₅,h₅⟩:=budget_small tc 3
  obtain ⟨d₆,p₆,h₆⟩:=budget_small (by positivity:0≤u^2*L) 1
  refine ⟨min d₁ (min d₂ (min d₃ (min d₄ (min d₅ d₆)))),by positivity,?_⟩
  intro n p k _ _ kn ku sr s sh
  simp only [le_min_iff] at sr
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆⟩:=sr
  exact ⟨step_small (h₁ n p k kn ku r₁).2.1 s,
    move_small kp wn sh (h₂ n p k kn ku r₂).2.1,
    fit_small bp ln cp (h₃ n p k kn ku r₃).1,
    bulk_small ap (h₄ n p k kn ku r₄).2.1,
    tilt_small kp (h₅ n p k kn ku r₅).2.1,
    price_small ln ur (h₆ n p k kn ku r₆).2.2⟩

#print axioms tiny_fields

end OrdinaryWildThreeHalves.EvenFit.Signed
