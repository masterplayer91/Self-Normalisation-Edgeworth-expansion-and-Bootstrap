import HD44.ObsPolyPaths
import HD44.UWaveTensor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Counts.SparseRank (popLinear)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {C M K A t : ℝ}
variable {P Q : RowLaw p} {s d z a θ : Vec p} {I : Finset (Fin p)} {D : Set (Rows n p)}
variable {Y : Correction.Faces n p} {F : Fin p → Cubic p}

open Cubic.Observed (JetMass polynomials movingFace massPrice tensor_mass jets_bound)
variable {q α B : ℝ}

/-- Preserve the actual fitted reference value at the deterministic
clipped center throughout expansion and polarization. -/
theorem popWave_polynomials (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (hm : JetMass P n q α A)
    (z : massPrice M (2*A) ≤ B) (ap : 1+4*M ≤ B) :
    ∃ F : Fin p → Cubic p, (∀ j,(F j).Normalized n P (3*B)) ∧
      (∀ j, polynomials P n q α j = (F j).face) ∧
      ∀ j, (F j).const = movingFace P n q α j 0 := by
  let g := fun j => Cubic.Observed.face P n (movingFace P n q α j)
  have hg : ∀ j, (g j).Bounded n B := by
    intro j
    have c := jets_bound (hm j 1 le_rfl (by decide)) (hm j 2 (by decide) (by decide))
      (hm j 3 (by decide) le_rfl)
    have h := tensor_mass mn mom rs (movingFace P n q α j 0) _ c
    exact ⟨h.total.trans z,h.number.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right z
      (zero_le_one.trans size_lb)))⟩
  exact popWave_tensor mn mom rs ap hg

theorem popWave_centered
    (eq : (Q:Measure (Vec p)) = (P:Measure (Vec p)).tilted (score n θ))
    (md : MeasurableSet D) (hf : ∀ j, Y j = (F j).face) (ha : ∀ j, (F j).const = a j)
    (ht : ∀ j, θ j = s j * d j) (z : Vec p) (t : ℝ) :
    ‖∫ X in D, popWave Y a s d z t X ∂sample P n‖ =
      Z (P:Measure (Vec p)) (score n θ) ^ n *
        ‖∫ X in D, blockWave n F (fun j => (F j).shift) s d z t X ∂sample Q n‖ := by
  rw [←show (fun j => (F j).const) = a from funext ha]
  exact popWave_transfer eq md hf ht z t

end HD44.Six.Osc.Retain
