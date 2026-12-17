import SelfNormalized.Section834Pattern
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000
variable [NeZero p] {s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

structure ThreeTrials (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (N : (Fin n → ℝ) → ℝ) (s f u T e h : ℝ) : Prop where
  direct : ∀ z : ℝ, |z| ≤ h → Nonempty (Trial ν x (fun _ => 0) (s+z/f) (u+z) e)
  refit : ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ e ∧
    ∀ w ∉ E, |N w| ≤ h/2 ∧ ∀ z : ℝ, |z| ≤ h →
    Nonempty (Trial ν (draw x w) (fun _ => 0) (s+z/f) (u+z+N w) e)
  shift : ∀ z : ℝ, |z| ≤ h →
    Nonempty (Trial ν x (fun w => N w/f) (s+z/f) (u+z+T) e)

theorem ThreeTrials.bands [NeZero n] (r : ThreeTrials ν x N s f u T e h) :
    ThreeBands ν x N s f u T e h := by
  refine ⟨?_,?_,fun z hz => ⟨(r.shift z hz).some.sides⟩⟩
  · intro z hz
    simpa only [add_zero] using (show Nonempty _ from ⟨(r.direct z hz).some.sides⟩)
  · obtain ⟨E,b,y⟩ := r.refit
    refine ⟨E,b, fun w hw => ⟨(y w hw).1, ?_⟩⟩
    intro z hz
    simpa only [add_zero] using (show Nonempty _ from ⟨((y w hw).2 z hz).some.sides⟩)

section
variable {ι : Type*} [Fintype ι]
variable {k l : ℕ} [NeZero k] [NeZero l] [NeZero (k+l)]
variable {B L r g : ℝ}
variable (w : Weights ι p) {P : ProbabilityMeasure (Vec p)}

/-- Applies to the ordinary one-sided wild double bootstrap. Hypotheses
are now tangent intersection and column estimates on the actual two arrays. -/
theorem by_trials (mom : Moments (P:Measure (Vec p)) M)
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
      ThreeTrials ν x J s f b T e h ∧ Scale η a f b T e h ∧
      V x = maximum .upper x + (b+T-a)/f ∧ 7*e ≤ f*u x) →
    |μ.real {x | wildDouble ν .upper x η a} - a| ≤
      ((6*M+M)*(r^2/N) + μ.real G + μ.real (closeBand Z (fun x => R x + u x) s)) +
      |μ.real {x | Z x ≤ s} - a| := by
  intro N d F H m₀ V Z R μ tests
  refine by_brackets (k:=k) (l:=l) w mom mn bn ln dn rp rd gn gb sl τ ν G u η a f fp ?_
  intro x hx
  obtain ⟨J,b,T,e,h,tr,sc,eq,bd⟩ := tests x hx
  exact ⟨J,b,T,e,h,tr.bands,sc,eq,bd⟩

end
#print axioms by_trials
end OrdinaryWildThreeHalves.Calibration.Endpoints
