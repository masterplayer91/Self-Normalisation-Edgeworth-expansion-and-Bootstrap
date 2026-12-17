import HD44.WZShiftFactor
import HD44.WYScaleAmp
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open TrialPoly
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m : ℕ} [NeZero n] [NeZero p] {Y : Rows n p}
variable {D : Rows m p} {I : Finset (Fin p)} {x : Arr p}
open Uniform.Cubic (selectSigns extendI)
open Winner (freq)
variable {P : RowLaw p} {M κ K b ρ q η T t h k : ℝ}

open Uniform.Cubic (len)

theorem amp_bound_all (κ : ℝ) (Y : Rows n p) (I : Finset (Fin p)) (u : I → Bool) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : I → ℝ,
      ‖amp Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) v i‖ ≤
        C * (1+len I x+len I v) := by
  let s := selectSigns I u
  let F := fun z : (I → ℝ) × (I → ℝ) => amp Y I s (canonicalTilt Y I s κ z.1) z.2 i
  have cf : Continuous F := (continuous_apply i).comp
    (amp_cont Y I s (canonicalTilt Y I s κ).continuous)
  have cmp := (Inner.compact_ball n I 1).prod (Inner.compact_ball n I 1)
  obtain ⟨C,bd⟩ := cmp.exists_bound_of_continuousOn cf.continuousOn
  refine ⟨max 0 C,le_max_left ..,?_⟩
  intro x v
  have hp := jointScale_pos I x v
  have mem : ((jointScale I x v)⁻¹ • x,(jointScale I x v)⁻¹ • v) ∈
      (innerBall n I 1) ×ˢ (innerBall n I 1) := by
    rcases I.eq_empty_or_nonempty with eq | ne
    · subst I
      simp [innerBall,len,extendI]
    · exact jointScale_mem n ne x v
  change ‖F (x,v)‖ ≤ max 0 C * jointScale I x v
  rw [show F (x,v) = _ from amp_scale Y I s κ x v i,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos hp,mul_comm]
  exact mul_le_mul_of_nonneg_right ((bd _ mem).trans (le_max_right ..)) hp.le

theorem amp_bound (_kp : 0 < κ) (Y : Rows n p) (I : Finset (Fin p)) (u : I → Bool) (i : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x v : I → ℝ,
      ‖amp Y I (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x) v i‖ ≤
        C * (1+len I x+len I v) :=
  amp_bound_all κ Y I u i

end HD44.Six.Counts.SparseRank.Tiles
