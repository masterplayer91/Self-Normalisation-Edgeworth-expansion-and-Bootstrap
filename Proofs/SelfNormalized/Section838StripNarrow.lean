import SelfNormalized.Section838StripReady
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
set_option maxHeartbeats 710000
open Set
variable [NeZero k] [NeZero m] [NeZero (k+m)] [NeZero p]
variable (w : Weights ι p)

/-- The exact band cost in Section837Coverage reduces to small widths computed
on the two separate halves. In particular the bill and the score denominator
are both included before imposing the cutoff. -/
theorem narrow {Λ f charge : ℝ}
    (ef : c = 7*charge/f) (law : dataClass P M κ U) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (bal₁ : k+m ≤ 3*k) (bal₂ : k+m ≤ 3*m)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j) (ws : ∑ j,ω j ≤ C)
    (rn : 0 ≤ r) (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (lw : weight A ρ u ≤ L) (cb : densityScale p*c ≤ b)
    (dd : logSize (k+m) p ≤ D) (up : D ≤ Λ*logSize (k+m) p)
    (ss : |s| ≤ L₀*√(logSize (k+m) p)) (dsmall : d^2 ≤ D/(k+m:ℕ))
    (rs : logSize (k+m) p^3/(k+m:ℕ) ≤ 1) :
    let n := k+m
    let Y := rowScore P w τ d
    let W := fun x : Rows n p => half w n D M τ B L d Y H c ω (halves k m x).1 +
                     half w n D M τ B L d Y H c ω (halves k m x).2

    let Z := fun x : Rows n p => maximum .upper x + g*empirical Y x
    let u := fun x : Rows n p => 7*(charge*bill (logSize n p ^3/n) H
        (logSize n p ^3/(n:ℝ)^2) ω x)/f
    let V := fun x : Rows n p =>
      w.radius n D M τ B L d Y (halves k m x).1 +
      w.radius n D M τ B L d Y (halves k m x).2 + u x
    let μ := Base.sample P n
    let E := {x | |maximum .upper x + shift n (scaled n g Y) x - s| ≤ W x ∧ densityScale p*W x < 1}
    let T := rateConstant M τ (L₀*r) B (L₀^2) L C H Λ b * (logSize n p ^3/n)
    μ.real (closeBand Z V s) ≤ μ.real E + T := by
  intro n Y W Z u' V μ E T
  let B₀ := {x | 1 ≤ densityScale p*W x}
  have cost : μ.real B₀ ≤ T :=
    (tail_all (τ:=τ) (d:=d) (s:=s) (g:=g) (ω:=ω) (ρ:=ρ) (u:=u) w
      law mn bn ln bal₁ bal₂ hn cn nn ws rn gn gb sl lw cb dd up ss dsmall rs).1
  have dom (x : Rows n p) : V x ≤ W x := by
    have base := half_split (D:=D) (M:=M) (τ:=τ) (B:=B) (L:=L) (d:=d) (Y:=Y)
      w hn cn nn (k:=k) (m:=m) x
    refine le_trans (le_of_eq ?_) base
    dsimp only [V,u']
    rw [ef];ring
  have sub : closeBand Z V s ⊆ E ∪ B₀ := by
    intro x hx
    by_cases ax : 1 ≤ densityScale p*W x
    · exact Or.inr ax
    apply Or.inl
    refine ⟨?_,lt_of_not_ge ax⟩
    rw [full_shift]
    exact (show |Z x-s| ≤ V x from hx).trans (dom x)
  exact (measureReal_mono sub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl cost))

#print axioms narrow
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
