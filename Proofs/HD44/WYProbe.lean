import HD44.WYProbeDef
import HD44.WYFull
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

open Uniform.Cubic (selectSigns select_abs signB orthant outside)
variable {d : Vec p}


theorem probe_coef_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) =>
      MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
        (canonicalTilt Y I (selectSigns I u) κ z.1) (extendI I z.2) 1) := by
  have ce (j : Fin p) := Inner.extend_cont I j
  have ct := (canonicalTilt Y I (selectSigns I u) κ).continuous
  have mc (j : Fin p) : Continuous (fun x => canonicalTilt Y I (selectSigns I u) κ x j) :=
    (continuous_apply j).comp ct
  apply continuous_pi
  intro i
  unfold MarkLF.faceCoef Uniform.Cubic.pair contract
  fun_prop

theorem scatter1_cont (Y : Rows n p) (i : Fin n) :
    Continuous (fun z => scatter1 Y z i) := by
  unfold scatter1
  fun_prop

theorem scatter2_cont (Y : Rows n p) (i j : Fin n) :
    Continuous (fun z => scatter2 Y z i j) := by
  unfold scatter2
  fun_prop

theorem wave4_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (i : Fin n) (u : I → Bool) :
    Continuous (Function.uncurry (wave4 Y q t I κ i u)) := by
  let s := selectSigns I u
  let Θ := canonicalTilt Y I s κ
  let a := fun z : (I → ℝ) × (I → ℝ) => amp Y I s (Θ z.1) z.2
  let b := fun z : (I → ℝ) × (I → ℝ) =>
    MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) (Θ z.1) (extendI I z.2) 1
  have ma (l : Fin n) : Continuous (fun z => a z l) :=
    (continuous_apply l).comp (amp_cont Y I s Θ.continuous)
  have mp (l : Fin n) : Continuous (fun z => scatter1 Y (b z) l) :=
    (scatter1_cont Y l).comp (probe_coef_cont Y q t I κ u)
  have mq (k l : Fin n) : Continuous (fun z => scatter2 Y (b z) k l) :=
    (scatter2_cont Y k l).comp (probe_coef_cont Y q t I κ u)
  change Continuous (fun z => Function.uncurry (gaussianWave Y I κ u) z *
    c4 (a z i) (scatter1 Y (b z) i) (scatter2 Y (b z) i i))
  apply Continuous.mul (gaussianWave_cont Y I κ u)
  unfold c4
  fun_prop

theorem wave33_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (i j : Fin n) (u : I → Bool) :
    Continuous (Function.uncurry (wave33 Y q t I κ i j u)) := by
  let s := selectSigns I u
  let Θ := canonicalTilt Y I s κ
  let a := fun z : (I → ℝ) × (I → ℝ) => amp Y I s (Θ z.1) z.2
  let b := fun z : (I → ℝ) × (I → ℝ) =>
    MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) (Θ z.1) (extendI I z.2) 1
  have ma (l : Fin n) : Continuous (fun z => a z l) :=
    (continuous_apply l).comp (amp_cont Y I s Θ.continuous)
  have mp (l : Fin n) : Continuous (fun z => scatter1 Y (b z) l) :=
    (scatter1_cont Y l).comp (probe_coef_cont Y q t I κ u)
  have mq (k l : Fin n) : Continuous (fun z => scatter2 Y (b z) k l) :=
    (scatter2_cont Y k l).comp (probe_coef_cont Y q t I κ u)
  change Continuous (fun z => Function.uncurry (gaussianWave Y I κ u) z *
    c33 (a z i) (a z j) (scatter1 Y (b z) i) (scatter1 Y (b z) j)
      (scatter2 Y (b z) i j + scatter2 Y (b z) j i))
  apply Continuous.mul (gaussianWave_cont Y I κ u)
  unfold c33
  fun_prop

theorem wave22_cont (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (i : Fin n) (u : I → Bool) :
    Continuous (Function.uncurry (wave22 Y q t I κ i u)) := by
  let s := selectSigns I u
  let Θ := canonicalTilt Y I s κ
  let a := fun z : (I → ℝ) × (I → ℝ) => amp Y I s (Θ z.1) z.2
  let b := fun z : (I → ℝ) × (I → ℝ) =>
    MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t)) (Θ z.1) (extendI I z.2) 1
  have ma (l : Fin n) : Continuous (fun z => a z l) :=
    (continuous_apply l).comp (amp_cont Y I s Θ.continuous)
  have mp (l : Fin n) : Continuous (fun z => scatter1 Y (b z) l) :=
    (scatter1_cont Y l).comp (probe_coef_cont Y q t I κ u)
  have mq (k l : Fin n) : Continuous (fun z => scatter2 Y (b z) k l) :=
    (scatter2_cont Y k l).comp (probe_coef_cont Y q t I κ u)
  change Continuous (fun z => Function.uncurry (gaussianWave Y I κ u) z *
    c22 (a z i) (scatter1 Y (b z) i) (scatter2 Y (b z) i i))
  apply Continuous.mul (gaussianWave_cont Y I κ u)
  unfold c22
  fun_prop

theorem correctionWave_rows (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p)) (κ : ℝ)
    (u : I → Bool) (x v : I → ℝ) :
    correctionWave Y q t r I κ u x v =
      (r:ℂ)*(∑ i,wave4 Y q t I κ i u x v) +
      (1/2)*(∑ i,∑ j,wave33 Y q t I κ i j u x v) -
      ∑ i,wave22 Y q t I κ i u x v := by
  rw [correctionWave,polyWave_rows]
  simp only [wave4,wave33,wave22,←mul_sum]
  ring

end HD44.Six.Counts.SparseRank.Tiles
