import HD44.WXGaussianDef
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

theorem contracted_factor (Y : Rows n p) (q t : ℝ) (θ : Vec p) (I : Finset (Fin p))
    (v : I → ℝ) (ν : ProbabilityMeasure ℝ) (a : Fin n → ℂ) :
    contracted Y q t θ I v (modelWord Y ν a) =
      Complex.exp (∑ i,a i^2/2) * contracted Y q t θ I v
        (fun _ f => symbolValue (Wild45.raw ν 4) a (markList Y (MarkLF.place faceLabels f))) := by
  unfold contracted
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [←mul_div_assoc,mul_sum]
  congr 1
  apply sum_congr rfl
  intro f _
  unfold contractedWord
  split_ifs
  · rw [modelWord,mixedAt,fittedCumulant_fold,mul_left_comm]
  · exact (mul_zero _).symm

/-- Separate the common Gaussian normalization from the finite word sum. -/
theorem modelWave_eq (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (rg : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (q t : ℝ) (ν : ProbabilityMeasure ℝ) (u : I → Bool) (x v : I → ℝ) :
    modelWave Y q t ν I κ u x v =
      gaussianWave Y I κ u x v * polyWave Y q t (Wild45.raw ν 4) I κ u x v := by
  obtain ⟨ht,th,_⟩ := canonicalTilt_spec mn kp law rg cl io (fun i _ => select_abs I u i) x
  rw [modelWave,contracted_factor,←mul_assoc,amp_gaussian ht th v]
  rfl

theorem gaussianWave_cont (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (gaussianWave Y I κ u)) := by
  have ce (j : Fin p) := Inner.extend_cont I j
  have ct := (canonicalTilt Y I (selectSigns I u) κ).continuous
  have mc (j : Fin p) : Continuous (fun x => canonicalTilt Y I (selectSigns I u) κ x j) :=
    (continuous_apply j).comp ct
  unfold Function.uncurry gaussianWave gaussEnvelope
  fun_prop

theorem polyWave_cont (Y : Rows n p) (q t r : ℝ) (I : Finset (Fin p))
    (κ : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (polyWave Y q t r I κ u)) := by
  let s := selectSigns I u
  let Θ := canonicalTilt Y I s κ
  have ct := Θ.continuous
  have ce (j : Fin p) := Inner.extend_cont I j
  have mc (j : Fin p) : Continuous (fun x => Θ x j) := (continuous_apply j).comp ct
  have mz (i : TrialPoly.Term p) : Continuous (fun z : (I → ℝ) × (I → ℝ) =>
      MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
        (Θ z.1) (extendI I z.2) 1 i) := by
    unfold MarkLF.faceCoef Uniform.Cubic.pair contract
    fun_prop
  change Continuous (fun z : (I → ℝ) × (I → ℝ) =>
    contracted Y q t (Θ z.1) I z.2 (fun _ f =>
      symbolValue (r:ℂ) (amp Y I s (Θ z.1) z.2) (markList Y (MarkLF.place faceLabels f))))
  unfold contracted
  apply continuous_finset_sum
  intro l _
  apply Continuous.div_const
  apply continuous_finset_sum
  intro f _
  unfold contractedWord
  split_ifs
  · exact (continuous_finset_prod _ fun i _ => mz (f i)).mul
      ((symbolValue_cont _ _).comp (amp_cont Y I s ct))
  · exact continuous_const

end HD44.Six.Counts.SparseRank.Tiles
