import SelfNormalized.Section834Whole
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable [NeZero p] {s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

structure ThreeBands (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (N : (Fin n → ℝ) → ℝ) (s f u T e h : ℝ) : Prop where
  direct : ∀ z : ℝ, |z| ≤ h →
    Nonempty (Sides (p:=p) (sample ν n) {w | maximum .upper (draw x w) ≤ s+z/f} (u+z) e)
  refit : ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ e ∧
    ∀ w ∉ E, |N w| ≤ h/2 ∧ ∀ z : ℝ, |z| ≤ h →
    Nonempty (Sides (p:=p) (sample ν n)
      {v | maximum .upper (draw (draw x w) v) ≤ s+z/f} (u+z+N w) e)
  shift : ∀ z : ℝ, |z| ≤ h →
    Nonempty (Sides (p:=p) (sample ν n) {w | moved x f N w ≤ s+z/f} (u+z+T) e)

theorem ThreeBands.local_fit (r : ThreeBands ν x N s f u T e h) :
    Local ν x N s f u T e h := by
  refine ⟨fun z hz => (r.direct z hz).some.bound,?_,fun z hz => (r.shift z hz).some.bound⟩
  obtain ⟨E,be,y⟩ := r.refit
  exact ⟨E,be,fun w ew => ⟨(y w ew).1,fun z hz => ((y w ew).2 z hz).some.bound⟩⟩

section
variable {ι : Type*} [Fintype ι]
variable {k l : ℕ} [NeZero k] [NeZero l] [NeZero (k+l)]
variable {B L r g : ℝ}
variable (w : Weights ι p) {P : ProbabilityMeasure (Vec p)}

/-- Applies to the ordinary one-sided wild double bootstrap. Hypotheses
are now local positive-law intersection inputs, not a bound on coverage
or an assumption on the calibrated level. -/
theorem by_brackets (mom : Moments (P:Measure (Vec p)) M)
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
      ThreeBands ν x J s f b T e h ∧ Scale η a f b T e h ∧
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
end
#print axioms by_brackets
end OrdinaryWildThreeHalves.Calibration.Endpoints
