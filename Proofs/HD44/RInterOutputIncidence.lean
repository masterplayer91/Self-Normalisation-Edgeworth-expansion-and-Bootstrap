import HD44.RLevelFaceCost
import HD44.RInterOutputGeometry
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {y : Spec p} {J : Coord p → ℝ} {nn : ∀ i, 0 ≤ J i}

theorem output_marked_prices (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ wt Y)
    (raw : RawMarkedPrices Y q t wt B) :
    MarkedCenterPrices Y q t wt B (5 * fittedOutputPrice η T) := by
  intro j l a ha hw
  dsimp only
  intro k hk
  have hJ := marking_diagonal ha hw
  obtain ⟨hr,hl,hu⟩ := fitted_center_window mn ep kp ku law loc lo rs pa ok j
  obtain ⟨rc,rh⟩ := raw j l a ha hw k hk
  have co := (output_cost (nn:=marking_nn covar l ha) loc hJ hr hl hu k (by omega)).1
  have ho := marked_output_cost (nn:=marking_nn covar l ha) loc hJ hr hl hu k (by omega)
  exact ⟨rc,rh,co.trans (le_mul_of_one_le_left (fittedOutputPrice_nn η loc.Ap) (by norm_num)),ho⟩

theorem RawMarkedPrices.center (raw : RawMarkedPrices Y q t wt B) :
    RawCenterPrices Y q t B := by
  let j : Fin p := ⟨0,NeZero.pos p⟩
  have h := raw j j 0 le_rfl (by simp) 2 le_rfl
  have he : marking covar j 0 = 0 := by funext i; simp [marking]
  simp only [he] at h
  simpa [RawCenterPrices,markedHorizontal,horizontal,Frame.fee,frame] using h

end HD44.Six.Counts.SparseRank.TrialPoly
