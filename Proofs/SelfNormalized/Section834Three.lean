import SelfNormalized.Section834Cells
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable [NeZero p] {s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

/-- The same coefficient N is used both in the refit and for
the randomly shifted statistic. -/
structure Three (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (N : (Fin n → ℝ) → ℝ) (s f u T e h : ℝ) : Prop where
  direct : ∀ z : ℝ, |z| ≤ h →
    Nonempty (Cells (sample ν n) (observed x (s+z/f) (fun _ => 0)) (u+z) e)
  refit : ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ e ∧
    ∀ w ∉ E, |N w| ≤ h/2 ∧ ∀ z : ℝ, |z| ≤ h →
    Nonempty (Cells (sample ν n) (observed (draw x w) (s+z/f) (fun _ => 0)) (u+z+N w) e)
  shift : ∀ z : ℝ, |z| ≤ h →
    Nonempty (Cells (sample ν n) (observed x (s+z/f) (fun w => N w/f)) (u+z+T) e)

theorem plain {t y : ℝ}
    (c : Cells (sample ν n) (observed x t (fun _ => 0)) y e) :
    |first ν x t - y| ≤ e := by
  have a := c.bound
  rw [all_observed] at a
  simp only [add_zero] at a
  exact a

theorem Three.local_fit (r : Three ν x N s f u T e h) :
    Local ν x N s f u T e h := by
  refine ⟨fun z hz => plain (r.direct z hz).some,?_,?_⟩
  · obtain ⟨E,be,y⟩ := r.refit
    exact ⟨E,be,fun w ew => ⟨(y w ew).1,fun z hz => plain ((y w ew).2 z hz).some⟩⟩
  · intro z hz
    have a := (r.shift z hz).some.bound
    rw [all_observed] at a
    exact a
#print axioms Three.local_fit
end OrdinaryWildThreeHalves.Calibration.Endpoints
