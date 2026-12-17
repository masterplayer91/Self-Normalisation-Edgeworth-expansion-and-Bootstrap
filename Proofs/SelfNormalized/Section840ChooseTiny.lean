import SelfNormalized.Section840ChooseScale
import SelfNormalized.Section840ChooseMotion
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided Motion
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S Y r:ℝ}
namespace Tiny
variable [NeZero n] [NeZero p]

theorem fit_small (bp:0<b) (ln:0≤L) (cp:0<cushion (slack ρ))
    (small:2*b*(1+L)/cushion (slack ρ)*((k:ℝ)+1)^1*rate n p≤1):
    2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion (slack ρ) * √n:=by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have t:√(k:ℝ)≤(k:ℝ)+1:=by
    have a:(k:ℝ)≤((k:ℝ)+1)^2:=by nlinarith only [sq_nonneg (k:ℝ),Nat.cast_nonneg (α:=ℝ) k]
    exact (sqrt_le_sqrt a).trans_eq (sqrt_sq (by positivity))
  have j:√D≤D*√D:=le_mul_of_one_le_left (sqrt_nonneg _) du
  have l:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul t j (sqrt_nonneg _) (by positivity)) (show 0≤1+L by positivity))
    (show 0≤2*b by positivity)
  refine l.trans ?_
  rw [pow_one,rate_sqrt_form] at small
  have r: 2*b*(((k:ℝ)+1)*(D*√D)*(1+L))/(cushion (slack ρ)*√n) ≤1:=by
    refine le_trans ?_ small
    unfold D
    exact le_of_eq (by ring)
  exact (div_le_one (by positivity)).mp r

theorem bulk_small (ap:0<a) (small:26/a*((k:ℝ)+1)^1*rate n p^2≤1):
    26*k*logSize n p≤a*n:=by
  let D:=logSize n p
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have d:D≤D^3:=by simpa using (pow_le_pow_right₀ du (by decide:1≤3))
  have l:=mul_le_mul (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right zero_le_one:(k:ℝ)≤k+1) (by norm_num:(0:ℝ)≤26))
    d dn (by positivity)
  refine l.trans ?_
  rw [pow_one,rate_squared] at small
  have r: 26*((k:ℝ)+1)*D^3/(a*n) ≤1:=by
    refine le_trans ?_ small
    unfold D
    exact le_of_eq (by ring)
  exact (div_le_one (by positivity)).mp r

theorem price_small (ln:0≤L) (ur:u*r≤1/16)
    (small:u^2*L*((k:ℝ)+1)^1*exp (((k:ℝ)+1)/16)*rate n p^2≤1):
    (k+1)*exp (u*(k+1)*r)*u^2*(rate n p)^2*L≤logSize n p:=by
  have v:u*((k:ℝ)+1)*r≤((k:ℝ)+1)/16:=by
    linarith only [mul_le_mul_of_nonneg_right ur (by positivity : 0≤(k:ℝ)+1)]
  have b:=mul_le_mul_of_nonneg_left (exp_le_exp.mpr v)
    (show 0≤u^2*L*((k:ℝ)+1)^1 by positivity)
  refine le_trans ?_ (((mul_le_mul_of_nonneg_right b (sq_nonneg (rate n p))).trans small).trans
    (logSize_ge_one n p))
  exact le_of_eq (by ring)

end Tiny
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
