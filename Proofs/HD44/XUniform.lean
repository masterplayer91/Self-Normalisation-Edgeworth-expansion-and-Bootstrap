import HD44.XPaired
import HD44.XCMExact
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]

open TrialPoly (covar)
variable {α : Fin p → ℂ} {β : Slot p → ℂ} {j' : ι → Slot p} {w : ι → ℂ}


theorem uniform_paired (mn : 0 ≤ M) (kp : 0 < κ) (K b ρ : ℝ) : UniformPaired M κ K b ρ := by
  intro B U H bo up hn
  obtain ⟨C,ch,c⟩ := face_bounds bo hn (le_max_left (1:ℝ) ((2/κ)^2*H^2))
  obtain ⟨G,gn,τ,tp,t⟩ := paired_estimate mn ch up
  refine ⟨G,gn,τ,tp,?_⟩
  intro n p _ _ hr P F q a I law fac chart ne io u x v hx hv
  obtain ⟨on,bd⟩ := angle_bound P (selectSigns I u) κ hx
  have f := c chart (select_abs I u) on bd hv
  obtain ⟨r₁,r₂⟩ := t n p hr law.std law.mom ne io f
  have eq := baseModel_exact n fac q a I κ u x v
  have pref := prefactor_wave n kp law I u x v
  dsimp only at eq pref
  rw [eq] at r₁ r₂
  rw [add_sub_cancel_left] at r₂
  refine ⟨?_,r₂⟩
  let s := selectSigns I u
  let θ := canonicalTilt P I s κ x
  let D := Uniform.Cubic.prefactor I θ (extendI I x) 0 v
  have h := mul_le_mul_of_nonneg_left r₁ (norm_nonneg D)
  unfold carrierWave at h
  rw [←norm_mul,mul_sub,←mul_assoc D (Complex.exp _),←mul_assoc ‖D‖,←mul_assoc ‖D‖,←norm_mul] at h
  unfold D θ s at h
  rw [pref,mul_add,mul_one] at h
  exact h

end HD44.Six.Counts.SparseRank.Pop
