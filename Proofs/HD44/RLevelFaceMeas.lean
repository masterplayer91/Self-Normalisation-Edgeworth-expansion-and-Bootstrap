import HD44.RLevelFaceVolume
import HD44.RInterFace
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}

theorem radialTaylor_meas (Y : Rows n p) (q t : ℝ) (s θ : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) : Measurable (radialTaylor Y q t s θ ν I) := by
  let d := fun (v : I → ℝ) j => extendI I v j / len I v
  have md (j : Fin p) : Measurable (fun v => d v j) :=
    (Uniform.Cubic.extend_meas I j).div (length_meas I)
  have ml := length_meas I
  have mz (i : Term p) : Measurable (fun v => MarkLF.faceCoef n
      (coefficients n (chart Y q t)) θ (d v) (len I v) i) := by
    unfold MarkLF.faceCoef Uniform.Cubic.pair contract
    fun_prop
  have ni {ξ : Type} [Fintype ξ] (j : ξ → Coord p) :
      Measurable (fun v => ∫ w,MarkLF.noiseBlock Y (signDir s θ) (signDir s (d v))
        (len I v) j w ∂sample ν n) := by
    have hf (j : Fin p) := HD44.Six.Counts.SparseRank.fit_meas Y j
    have hs (a b : Fin p) : Measurable (fun w => noiseSlot Y w a b) := by
      unfold noiseSlot gram weighted
      fun_prop
    have h : Measurable (fun z : (I → ℝ) × Vec n => MarkLF.noiseBlock Y (signDir s θ)
        (signDir s (d z.1)) (len I z.1) j z.2) := by
      unfold MarkLF.noiseBlock Uniform.Cubic.pair signDir
      fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=sample ν n)).measurable
  change Measurable (fun v => MarkLF.lowerTaylor Y (signDir s θ) (signDir s (d v)) (len I v) ν
    (MarkLF.faceCoef n (coefficients n (chart Y q t)) θ (d v) (len I v)) faceLabels)
  unfold MarkLF.lowerTaylor
  apply Finset.measurable_sum
  intro l _
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro f _
  unfold MarkLF.lowerWord
  split_ifs
  · exact (Finset.measurable_prod _ fun i _ => mz (f i)).mul (ni _)
  · exact measurable_const

def centeredWave (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ : ℝ) :=
  fun v => posWeight I θ x v * prefactor I θ 0 σ v * radialTaylor Y q t s θ ν I v

theorem centeredWave_meas (Y : Rows n p) (q t : ℝ) (s θ x : Vec p) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (σ : ℝ) : Measurable (centeredWave Y q t s θ x ν I σ) :=
  ((posWeight_meas ..).mul (pre_meas ..)).mul (radialTaylor_meas ..)

end HD44.Six.Counts.SparseRank.TrialPoly
