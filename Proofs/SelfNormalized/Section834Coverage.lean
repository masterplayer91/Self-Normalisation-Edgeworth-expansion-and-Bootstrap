import SelfNormalized.Section834Three
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable {ι : Type*} [Fintype ι]
variable {k l : ℕ} [NeZero p] [NeZero k] [NeZero l] [NeZero (k+l)]
variable {B L r g s : ℝ}
variable (w : Weights ι p) {P : ProbabilityMeasure (Vec p)}

/-- Applies to the ordinary one-sided wild double bootstrap. Hypotheses
are now local positive-law intersection inputs, not a bound on coverage
or an assumption on the calibrated level. -/
theorem coverage (mom : Moments (P:Measure (Vec p)) M)
    (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L) (dn : 1 ≤ D)
    (rp : 0 < r) (rd : r ≤ D) (gn : 0 ≤ g) (gb : g ≤ B*√D)
    (sl : 1+|s| ≤ L*√D) (τ : ℝ) (ν : ProbabilityMeasure ℝ)
    (G : Set (Rows (k+l) p)) (u : Rows (k+l) p → ℝ)
    (η a f : ℝ) (fp : 0 < f) :
    let N := k+l
    let d := √(r/(N:ℝ))
    let F := w.forms
    let H := scoreFn (P:Measure (Vec p)) τ d F.quad F.cube F.envelope w.lin
    let m₀ := ∫ v, lead d F.quad F.cube w.lin v ∂(P:Measure (Vec p))
    let V := fun x : Rows N p => maximum .upper x + g*(empirical (F.fitted w.lin τ d (vectorMean x)) x - m₀)
    let Z := fun x : Rows N p => maximum .upper x + g*empirical H x
    let R := fun x => w.radius N D M τ B L d H (halves k l x).1 +
                      w.radius N D M τ B L d H (halves k l x).2
    let μ := sample P N
    (∀ x ∉ G, ∃ (J : (Fin N → ℝ) → ℝ) (b T e h : ℝ),
      Three ν x J s f b T e h ∧ Scale η a f b T e h ∧
      V x = maximum .upper x + (b+T-a)/f ∧ 7*e ≤ f*u x) →
    |μ.real {x | wildDouble ν .upper x η a} - a| ≤
      ((6*M+M)*(r^2/N) + μ.real G + μ.real (closeBand Z (fun x => R x + u x) s)) +
      |μ.real {x | Z x ≤ s} - a| := by
  intro N d F H m₀ V Z R μ tests
  have eq : {x : Rows N p | wildDouble ν .upper x η a} =
      {x | doubleEvent (first ν x) (again ν x) η a (maximum .upper x)} :=
    Set.ext fun x => rule_identity ν x η a
  rw [eq]
  refine (abs_sub_le _ (μ.real {x | Z x ≤ s}) _).trans (add_le_add ?_ le_rfl)
  apply w.double_estimate (k:=k) (l:=l) mom mn bn ln dn rp rd gn gb sl
    (maximum .upper) τ (first ν) (again ν) G u η a f fp
  intro x hx
  obtain ⟨J,b,T,e,h,t,c,eqv,fee⟩ := tests x hx
  exact ⟨a-T,5*e,2*e,t.local_fit.to_window c (V x) eqv,by linarith only [fee]⟩
#print axioms coverage
end OrdinaryWildThreeHalves.Calibration.Endpoints
