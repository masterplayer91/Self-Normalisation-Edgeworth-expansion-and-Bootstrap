import HD44.XGPoly
import HD44.XGCancel
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open Winner (freq)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {F : Mat p} {P : RowLaw p}
variable {M κ K b ρ q t h k η T : ℝ}
variable {s d θ z : Vec p} {x v : I → ℝ}

section
variable {E : Type} [TopologicalSpace E] {θ : E → Vec p} {v : E → I → ℝ} {i l : E → Vec p}

theorem amp_cont (hθ : Continuous θ) (hv : Continuous v) (hi : Continuous i) (s : Vec p) :
    Continuous (fun x => amp I s (θ x) (v x) (i x)) := by
  unfold amp Uniform.Cubic.pair
  fun_prop

theorem arr_cont (n : ℕ) (hi : Continuous i) :
    Continuous (fun x => shiftArr n (i x)) := by
  unfold shiftArr
  fun_prop

theorem extend_cont (hv : Continuous v) :
    Continuous (fun x => extendI I (v x)) := by
  apply continuous_pi
  intro j
  by_cases hj : j ∈ I
  · simp only [extendI,hj,dif_pos];fun_prop
  simp only [extendI,hj,dif_neg,not_false_eq_true];exact continuous_const

theorem shiftP_cont (n : ℕ) (F : Mat p) (q t : ℝ)
    (hθ : Continuous θ) (hv : Continuous v) (hi : Continuous i) :
    Continuous (fun x => shiftP n F q t I (θ x) (v x) (i x)) := by
  have hx := extend_cont hv
  have ha := arr_cont n hi
  unfold shiftP Uniform.Cubic.pair
  fun_prop

theorem shiftQ_cont (n : ℕ) (F : Mat p) (q t : ℝ)
    (hθ : Continuous θ) (hv : Continuous v) (hi : Continuous i) (hl : Continuous l) :
    Continuous (fun x => shiftQ n F q t I (θ x) (v x) (i x) (l x)) := by
  have hx := extend_cont hv
  have ha : Continuous (fun x => ![shiftArr n (i x),shiftArr n (l x)]) := by
    apply continuous_pi
    intro r
    fin_cases r
    · exact arr_cont n hi
    · exact arr_cont n hl
  unfold shiftQ Uniform.Cubic.pair
  fun_prop
end

attribute [local fun_prop] amp_cont shiftP_cont shiftQ_cont

theorem scalar4_cont (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) :
    Continuous (fun z : Vec p × ((I → ℝ) × (I → ℝ)) => probeScalar4 n P F q t I κ z.1 u z.2) := by
  unfold probeScalar4 Tiles.c4
  dsimp only
  fun_prop

theorem scalar33_cont (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) :
    Continuous (fun z : (Vec p × Vec p) × ((I → ℝ) × (I → ℝ)) =>
      probeScalar33 n P F q t I κ z.1.1 z.1.2 u z.2) := by
  unfold probeScalar33 Tiles.c33
  dsimp only
  fun_prop

theorem scalar22_cont (n : ℕ) (P : RowLaw p) (F : Mat p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) :
    Continuous (probeScalar22Sigma n P F q t I κ u) := by
  unfold probeScalar22Sigma
  fun_prop

end HD44.Six.Counts.SparseRank.Pop
