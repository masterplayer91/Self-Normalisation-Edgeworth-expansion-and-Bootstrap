import SelfNormalized.Section839TailGlue
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open WildCountSupport.Specification (correl)
variable {k m n p : ℕ}
variable {P : ProbabilityMeasure (Vec p)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K η s g C H c d a b r R t : ℝ}
set_option maxHeartbeats 2100000

open Base
open OrdinaryWildThreeHalves.EvenFit.Moving (weight)
variable {ι : Type*} [Fintype ι] {τ ρ u Λ f charge L₀ Q X T V β B₀ : ℝ}
variable {ω:Fin p→ℝ}
set_option maxHeartbeats 4400000
variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]

def rawCost (M K η B B₀ L C H Λ b u ρ:ℝ) :=
  let L₀:=Response.factor η
  let T:=uniformRate M B L₀ B₀ L C H Λ b
  let X:=2*profileBudget M B₀ Λ L₀ 1 u ρ B
  fullCost M K η L₀ X T

/-- A uniform bound for both excursions of the data-dependent strip at
any central threshold, including low and negative levels. -/
theorem raw_band (w : Weights ι p)
    (h : Response.Central P F M κ K η (Response.height η p) s)
    (mn : 0 ≤ M) (bn : 0 ≤ B₀) (ln : 1 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ 7*charge/f) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (gn : 0 ≤ g) (gb : g ≤ B₀*√D) (sl : 1+|s| ≤ L*√D)
    (cb : densityScale p*(7*charge/f) ≤ b)
    (dd : logSize (k+m) p ≤ D) (dl : D ≤ Λ*logSize (k+m) p)
    (dsmall : d^2 ≤ D/(k+m:ℕ)) (ct : |τ|≤B^4)
    (gap:projectedGap P 1 u ρ) (gu:0<u) (gr:0≤ρ) (ru:ρ<1)
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let extra := fun x : Rows n p => 7*(charge*bill (logSize n p ^3/n) H
        (logSize n p ^3/(n:ℝ)^2) ω x)/f
    let V := fun x : Rows n p =>
      w.radius n D M τ B₀ L d Y (halves k m x).1 +
      w.radius n D M τ B₀ L d Y (halves k m x).2 + extra x
    (Base.sample P n).real (closeBand Z V s) ≤
      rawCost M K η B B₀ L C H Λ b u ρ*(logSize n p^3/n) := by
  intro n Y Z extra V
  let L₀:=Response.factor η
  let T:=uniformRate M B L₀ B₀ L C H Λ b
  let X:=2*profileBudget M B₀ Λ L₀ 1 u ρ B
  let G:=fun j (l:ℕ) (μ:Measure (Rows l p))=>profile μ
    (adjusted n (s/(2*√n)) j (scaled n g Y)) (logSize n p^2/n)
  let G₀:=fun j=>G j m (Base.sample P m)+G j k (Base.sample P k)
  let G₁:=fun j=>G j m (tilt n m P s 1 j)+G j k (tilt n k P s 1 j)
  have lp:0≤L₀:=zero_le_one.trans (Response.fac_one _)
  have lo:=zero_le_one.trans ln
  have dp:=zero_lt_one.trans_le (logSize_ge_one n p)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (NeZero.pos _)
  have ep:0<logSize n p^2/n:=by positivity
  have rn:0≤logSize n p^3/n:=by positivity
  have ss:|s|≤L₀*√(logSize n p):=h.sq.trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (Response.log_mono _ _)) lp)
  have tn:0≤T:=(uniformRate_pos ..).le
  have xn:0≤X:=mul_nonneg (by norm_num) (profileBudget_pos mn ru).le
  have t0:=rate_cap ct M L₀ B₀ L C H Λ b
  have cap:=(band_cost (M:=M) (τ:=τ) (A:=L₀*1) (B:=B₀) (K:=L₀^2) (L:=L) (C:=C) (H:=H)
    dd dl cn cb).trans (mul_le_mul_of_nonneg_right t0 rn)
  -- Only the width's lower floor 1·D²/n is needed in this use of Guard.
  have lw: weight (-2) 0 0 ≤ L:=by
    norm_num [weight,EvenFit.Motion.cushion]
    exact ln
  have pf (j:Fin p):(0≤G₀ j ∧ G₀ j≤X) ∧ (0≤G₁ j ∧ G₁ j≤X):=
    profile_pair (w:=w) h.law mn bn gn gb dd dl ss gap gu gr ru bal₁ bal₂ ct j d
  rcases le_total s 3 with hs|hs
  · have ub:=unweighted_band (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) w ep
      (rfl:7*charge/f=_) h.law mn bn lo bal₁ bal₂ hn cn nn ws zero_lt_one gn gb sl
      lw cb dd dl ss dsmall rs
    have qa:=sum_price (V:=markCost (M+1) (L₀*1) (L₀^2)) lp ss tn cap zero_le_one
      (axes_low h hs L₀) xn (G:=G₀) fun j=>(pf j).1
    simp only [one_mul] at qa
    exact low_total mn rn t0 qa ub
  · have sc:=(central_location (n:=n) h hs).1
    have ub:=high_level (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) w ep hs lp sc
      (rfl:7*charge/f=_) h.law mn bn lo bal₁ bal₂ hn cn nn ws zero_lt_one gn gb sl
      lw cb dd dl ss dsmall rs
    have qa:=sum_price (V:=markCost (M+1) (L₀*1) (L₀^2)) lp ss tn cap
      (W:=fee M L₀ 1 (2+2*L₀)*exp (-(s^2)/2)) (by unfold fee;positivity)
      (axes_high h L₀) xn (G:=G₁) fun j=>(pf j).2
    exact high_total h mn rs t0 qa ub

#print axioms raw_band
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
