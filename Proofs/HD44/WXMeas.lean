import HD44.WXSymbolRow
import HD44.WXDef
import HD44.WInnerCompact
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


theorem symbolValue_cont (r : ℂ) (vs : List (Fin n → ℂ)) :
    Continuous (fun a => symbolValue r a vs) := by
  match vs with
  | [] =>
    change Continuous (fun a => 1 + symbol0 r a)
    unfold symbol0
    fun_prop
  | [v] =>
    change Continuous (fun a => symbol1 r a v)
    unfold symbol1
    fun_prop
  | [v,w] =>
    change Continuous (fun a => symbol2 r a v w)
    unfold symbol2
    fun_prop
  | _ :: _ :: _ :: _ =>
    simp only [symbolValue]
    exact continuous_const

theorem modelWord_cont (Y : Rows n p) (ν : ProbabilityMeasure ℝ) (l : ℕ)
    (f : Fin l → TrialPoly.Term p) : Continuous (fun a => modelWord Y ν a l f) := by
  unfold modelWord mixedAt
  simp_rw [fittedCumulant_fold]
  exact Continuous.mul (by fun_prop) (symbolValue_cont _ _)

theorem amp_cont (Y : Rows n p) (I : Finset (Fin p)) (s : Vec p)
    {Θ : (I → ℝ) → Vec p} (ct : Continuous Θ) :
    Continuous (fun z : (I → ℝ) × (I → ℝ) => amp Y I s (Θ z.1) z.2) := by
  have ce (j : Fin p) := Inner.extend_cont I j
  have mc (j : Fin p) : Continuous (fun x => Θ x j) := (continuous_apply j).comp ct
  apply continuous_pi
  intro i
  unfold amp Uniform.Cubic.frequency Uniform.Cubic.pair Uniform.Cubic.project signDir
  fun_prop

theorem modelWave_cont (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (modelWave Y q t ν I κ u)) := by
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
    prefactor I (Θ z.1) (extendI I z.1) 0 z.2 *
      contracted Y q t (Θ z.1) I z.2 (modelWord Y ν (amp Y I s (Θ z.1) z.2)))
  apply Continuous.mul (Inner.pref_cont ct 0)
  unfold contracted
  apply continuous_finset_sum
  intro l _
  apply Continuous.div_const
  apply continuous_finset_sum
  intro f _
  unfold contractedWord
  split_ifs
  · exact (continuous_finset_prod _ fun i _ => mz (f i)).mul
      ((modelWord_cont Y ν l f).comp (amp_cont Y I s ct))
  · exact continuous_const

theorem modelWave_meas (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Measurable (Function.uncurry (modelWave Y q t ν I κ u)) :=
  (modelWave_cont Y q t ν I κ u).measurable

end HD44.Six.Counts.SparseRank.Tiles
