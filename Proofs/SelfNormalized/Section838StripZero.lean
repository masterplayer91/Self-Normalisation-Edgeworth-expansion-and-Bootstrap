import SelfNormalized.Section838StripBad
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 800000
variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable (w : Weights ι p)

/-- Zero tilt. This is useful at low central levels, where the number
of coordinates can be controlled separately. -/
theorem unweighted_band {Λ f charge : ℝ} (ep : 0 < δ)
    (ef : c = 7*charge/f) (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (rp : 0 < r) (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (lw : weight A ρ u ≤ L) (cb : densityScale p*c ≤ b)
    (dd : logSize (k+m) p ≤ D) (up : D ≤ Λ*logSize (k+m) p)
    (ss : |s| ≤ L₀*√(logSize (k+m) p)) (dsmall : d^2 ≤ D/(k+m:ℕ))
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let u := fun x : Rows n p => 7*(charge*bill (logSize n p ^3/n) H
        (logSize n p ^3/(n:ℝ)^2) ω x)/f
    let V := fun x : Rows n p =>
      w.radius n D M τ B L d Y (halves k m x).1 +
      w.radius n D M τ B L d Y (halves k m x).2 + u x
    let μ := Base.sample P n
    let T := rateConstant M τ (L₀*r) B (L₀^2) L C H Λ b * (logSize n p ^3/n)

    let β := budget n p M τ (L₀*r) B (L₀^2) L D C H c
    let scatter := markCost (M+1) (L₀*r) (L₀^2)*(logSize n p/n)
    let R := fun j l => profile (Base.sample P l)
        (adjusted n (s/(2*√n)) j (scaled n g Y)) δ


    μ.real (closeBand Z V s) ≤
        (∑ j : Fin p, (R j m + R j k)*(5*β+2*(|s|+1/densityScale p+1)*scatter+δ)) + T := by
  intro n Y Z u' V μ T β scatter R'
  have zero : |(0:ℝ)| ≤ L₀*√(logSize n p) := by
    rw [abs_zero]; exact (abs_nonneg _).trans ss
  have raw := priced_band (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) (ρ:=ρ) (u:=u)
    (t:=0) w (le_refl (0:ℝ)) zero ep ef law mn bn ln bal₁ bal₂ hn cn nn ws rp gn gb sl lw cb
      dd up ss dsmall rs
  have eq (l : ℕ) (j : Fin p) : tilt (k+m) l P 0 r j = Base.sample P l := by
    unfold tilt
    simp only [zero_div,zero_mul,sum_const_zero]
    exact tilted_const (Base.sample P l) 0
  have de : discountCost (k+m) p M r 0 0 = 1 := by simp [discountCost]
  simpa only [no_exception,measureReal_empty,zero_add,de,one_mul,eq] using raw

#print axioms unweighted_band
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
