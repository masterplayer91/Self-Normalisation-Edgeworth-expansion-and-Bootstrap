import HD44.VIdentityGeneral
import HD44.VCommon
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Osc.Retain
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Window
open Uniform.Cubic (prefactor inside pair On gau gau_int pre_meas extend_meas extendI
  len product_inverse outside outside_meas normalDensity)
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {B G σ c₀ R : ℝ}
variable {P Q : RowLaw p} {θ s x : Vec p} {I : Finset (Fin p)}


open Correction (Faces)
variable {Y : Faces n p} {D : Set (Rows n p)} {a : Vec p}

theorem point_meas (ym : ∀ j, Measurable (Y j)) (a s : Vec p) (j : Fin p) :
    Measurable (fun X => point Y a s X j) :=
  (measurable_const.mul (Counts.SparseRank.pop_meas j)).sub ((ym j).sub measurable_const)

/-- Inversion on the observed chart, with the entire tilt vector supported
on the selected minor. No coordinate sign restriction is needed. -/
theorem density_identity (P : RowLaw p) (ym : ∀ j, Measurable (Y j)) (dm : MeasurableSet D)
    (yb : ∃ B,∀ X ∈ D,∀ j, |point Y a s X j| ≤ B)
    (ht : On θ I) (x : Vec p) (sp : 0 < σ) :
    Integrable (inversion P Y a D s θ x I σ) ∧
    (∫ v,inversion P Y a D s θ x I σ v) =
      (((2*Real.pi)^I.card * density P Y a D s x I σ : ℝ) : ℂ) :=
  inversion_integral (Y:=point Y a s) (sample P n) (point_meas ym a s) dm yb ht x sp

theorem density_remainder (ym : ∀ j, Measurable (Y j)) (dm : MeasurableSet D)
    (yb : ∃ B,∀ X ∈ D,∀ j, |point Y a s X j| ≤ B)
    (ht : On θ I) (sp : 0 < σ)
    (out : ‖∫ v in outside n I c₀,inversion P Y a D s θ x I σ v‖ ≤ R) :
    IntegrableOn (inversion P Y a D s θ x I σ) (outside n I c₀)ᶜ ∧
    ‖(((2*Real.pi)^I.card * density P Y a D s x I σ : ℝ) : ℂ) -
      ∫ v in (outside n I c₀)ᶜ,inversion P Y a D s θ x I σ v‖ ≤ R := by
  obtain ⟨i,e⟩ := density_identity P ym dm yb ht x sp
  refine ⟨i.integrableOn,?_⟩
  rw [←e,←integral_add_compl (outside_meas n I c₀) i,add_sub_cancel_right]
  exact out

theorem density_reduction (ym : ∀ j, Measurable (Y j)) (dm : MeasurableSet D)
    (yb : ∃ B,∀ X ∈ D,∀ j, |point Y a s X j| ≤ B)
    (ht : On θ I) (sp : 0 < σ)
    (out : ‖∫ v in outside n I c₀,inversion P Y a D s θ x I σ v‖ ≤ R) :
    ‖(density P Y a D s x I σ : ℂ) - lowPart P Y a D s θ x I σ c₀‖ ≤ R := by
  have h := (density_remainder ym dm yb ht sp out).2
  have rp : 1 ≤ (2 * Real.pi)^I.card := one_le_pow₀ (by linarith only [Real.two_le_pi])
  rw [Complex.ofReal_mul] at h
  rw [lowPart,←Complex.ofReal_pow]
  exact remove_factor rp h

end HD44.Six.Osc.Retain
