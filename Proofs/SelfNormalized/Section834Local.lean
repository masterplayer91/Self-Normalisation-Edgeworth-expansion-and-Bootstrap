import SelfNormalized.Section834Outer
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open Base
variable {α : Type*} [MeasurableSpace α] {μ : Measure α}
variable {M D K A : ℝ} {m n p : ℕ}
set_option maxHeartbeats 1800000

variable [NeZero p] {η a b s f u e T h : ℝ} {ν : ProbabilityMeasure ℝ}
variable {x : Rows n p} {N : (Fin n → ℝ) → ℝ}

/-- All three ordinary multiplier approximations at a fixed reference level.
Only the conditional draw is exceptional in the second line. -/
structure Local (ν : ProbabilityMeasure ℝ) (x : Rows n p)
    (N : (Fin n → ℝ) → ℝ) (s f u T e h : ℝ) : Prop where
  direct : ∀ z : ℝ, |z| ≤ h → |first ν x (s+z/f) - (u+z)| ≤ e
  refit : ∃ E : Set (Fin n → ℝ), (sample ν n).real E ≤ e ∧
    ∀ w ∉ E, |N w| ≤ h/2 ∧ ∀ z : ℝ, |z| ≤ h →
      |first ν (draw x w) (s+z/f) - (u+z+N w)| ≤ e
  shift : ∀ z : ℝ, |z| ≤ h →
    |(sample ν n).real {w | moved x f N w ≤ s+z/f} - (u+z+T)| ≤ e

theorem Local.outer (l : Local ν x N s f u T e h)
    (ep : 0 < e) (bp : 0 < b) (bu : b ≤ 1) (wide : |b-u| + 2*e ≤ h/2) :
    |again ν x b - (b+T)| ≤ 4*e := by
  obtain ⟨E,bad,j⟩ := l.refit
  have hl : |b-u-2*e| ≤ h/2 := (abs_sub ..).trans (by rwa [abs_of_pos (by positivity : 0 < 2*e)])
  have hr : |b-u+2*e| ≤ h/2 := (abs_add_le ..).trans (by rwa [abs_of_pos (by positivity : 0 < 2*e)])
  have hh : h/2 ≤ h := by simpa only [add_halves] using (le_add_of_nonneg_right ((abs_nonneg _).trans hl) : h/2 ≤ h/2+h/2)
  apply outer_compare ν x N E bp bu bad
  · intro w hw
    obtain ⟨v,k⟩ := j w hw
    have z := k (b-u-2*e-N w) ((abs_sub ..).trans ((add_le_add hl v).trans_eq (add_halves _)))
    exact (sub_le_iff_le_add.mp (abs_le.mp z).2).trans_lt (by linarith only [ep])
  · intro w hw
    obtain ⟨v,k⟩ := j w hw
    have z := k (b-u+2*e-N w) ((abs_sub ..).trans ((add_le_add hr v).trans_eq (add_halves _)))
    exact le_trans (by linarith only [ep]) (le_sub_iff_add_le.mp (abs_le.mp z).1)
  · have a := (abs_le.mp (l.shift _ (hl.trans hh))).1
    exact le_trans (show b-2*e+T-e ≤ -e+(u+(b-u-2*e)+T) by linarith only) (le_sub_iff_add_le.mp a)
  · have a := (abs_le.mp (l.shift _ (hr.trans hh))).2
    exact le_trans (sub_le_iff_le_add.mp a) (by linarith only)

#print axioms Local.outer
end OrdinaryWildThreeHalves.Calibration.Endpoints
