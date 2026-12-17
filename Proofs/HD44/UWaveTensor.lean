import HD44.EmpiricalStrips
import HD44.UWaveTransfer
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

open Cubic (Tensor Mixed empirical_input centered_weaken)

/-- Polarization preserves the specified constant. The assertion is
existential because an arbitrary representation of a cubic need not
choose that constant when one of its affine inputs is identically one. -/
theorem tensor_constant (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (ap : 1+4*M ≤ A) {g : Tensor p} (h : g.Bounded n A) :
    ∃ f : Cubic p, f.Normalized n P (3*A) ∧ (g.eval P : Rows n p → ℝ) = f.face ∧
      f.const = g.constant := by
  choose U hu eq using empirical_input mn mom rs
  let w : Mixed p := ⟨g.count,g.constant,g.w,fun i => U (g.label i 0),
    fun i => U (g.label i 1),fun i => U (g.label i 2)⟩
  have hw : w.Bounds n P A :=
    ⟨by linarith,h.total,h.number,fun i => centered_weaken (hu _) ap,
      fun i => centered_weaken (hu _) ap,fun i => centered_weaken (hu _) ap⟩
  refine ⟨w.form,w.to_poly hw,Eq.trans ?_ w.to_face,rfl⟩
  funext X
  simp only [w,Mixed.face,Tensor.eval,eq]

theorem popWave_tensor (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (ap : 1+4*M ≤ A)
    {g : Fin p → Tensor p} (h : ∀ j, (g j).Bounded n A) :
    ∃ F : Fin p → Cubic p, (∀ j,(F j).Normalized n P (3*A)) ∧
      (∀ j, ((g j).eval P : Rows n p → ℝ) = (F j).face) ∧
      ∀ j, (F j).const = (g j).constant := by
  choose F norm he hc using fun j => tensor_constant mn mom rs ap (h j)
  exact ⟨F,norm,he,hc⟩

theorem popWave_empirical (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (rs : goalRate n p ≤ 1) (ap : 1+4*M ≤ A) (h : Cubic.Empirical P A Y) :
    ∃ F : Fin p → Cubic p, (∀ j,(F j).Normalized n P (3*A)) ∧
      (∀ j, Y j = (F j).face) ∧
      ∀ j, ∃ g : Tensor p, g.Bounded n A ∧ Y j = g.eval P ∧ (F j).const = g.constant := by
  choose g hg he using h
  obtain ⟨F,norm,hf,hc⟩ := popWave_tensor mn mom rs ap hg
  exact ⟨F,norm,fun j => (he j).trans (hf j),fun j => ⟨g j,hg j,he j,hc j⟩⟩

end HD44.Six.Osc.Retain
