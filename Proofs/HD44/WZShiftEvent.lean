import HD44.WZShiftSigns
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

theorem probe_decompose (Y : Rows n p) (qn : 0 ≤ q) (t : ℝ) (I : Finset (Fin p))
    (i l : Fin n) (h k : ℝ) :
    probe n q t (trim Y) (trim Y i) (trim Y l) h k I =
      ∑ u : I → Bool,(freq n).real {z : Vec n | ∀ j : I, boundAt (trim Y) q t j <
        selectSigns I u j * (∑ a,z a*trim Y a j)/√(n:ℝ) + probeShift Y q t I i l h k u j} := by
  refine (probe_partition Y qn t I i l h k).trans (sum_congr rfl ?_)
  intro u _
  exact congrArg (freq n).real (probe_piece Y q t I i l h k u)

theorem probe_right_zero (Y : Rows n p) (q t : ℝ) (i l : Fin n) (h : ℝ) :
    probe n q t (trim Y) (trim Y i) 0 h 0 =
    probe n q t (trim Y) (trim Y i) (trim Y l) h 0 := by
  have eq : extendRows (trim Y) (trim Y i) (0 : Vec p) h 0 =
      extendRows (trim Y) (trim Y i) (trim Y l) h 0 := by
    simp only [extendRows,zero_smul]
  funext I
  simp only [probe,eq,zero_mul,add_zero]

theorem probeShift_zero (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (i l : Fin n) (u : I → Bool) :
    probeShift Y q t I i l 0 0 u = 0 := by
  funext j
  simp [probeShift,chart_center]

theorem probeWave_zero (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (i l : Fin n) :
    probeWave Y q t I κ i l 0 0 = gaussianWave Y I κ := by
  funext u x v
  simp [probeWave,probeShift_zero,Uniform.Cubic.pair]

end HD44.Six.Counts.SparseRank.Tiles
