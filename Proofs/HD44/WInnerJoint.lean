import HD44.RDensityIntegral
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill
open Uniform.Cubic (extendI On len signDir contract prefactor)
open TrialPoly
open Wild45 (W₁ W₂)
set_option maxHeartbeats 700000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ σ b ρ q t R c₀ : ℝ}
variable {I : Finset (Fin p)} {s θ : Vec p} {ν : ProbabilityMeasure ℝ}
variable {ι : Type} [Fintype ι]
variable {x : I → ℝ}

variable {Θ : (I → ℝ) → Vec p}

/-- Joint spatial and frequency measurability, including the zero frequency. -/
theorem inner_wave_meas (Y : Rows n p) (q t : ℝ) (s : Vec p) (mt : Measurable Θ)
    (ν : ProbabilityMeasure ℝ) (σ : ℝ) :
    Measurable (fun z : (I → ℝ) × (I → ℝ) =>
      tileWave Y q t s (Θ z.1) (extendI I z.1) ν I σ z.2) := by
  let d := fun (v : I → ℝ) j => extendI I v j / len I v
  have me (j : Fin p) := Uniform.Cubic.extend_meas I j
  have md (j : Fin p) : Measurable (fun v => d v j) := (me j).div (length_meas I)
  have ml := length_meas I
  have mc (j : Fin p) : Measurable (fun x => Θ x j) := (measurable_pi_apply j).comp mt
  have mz (i : TrialPoly.Term p) : Measurable (fun z : (I → ℝ) × (I → ℝ) => MarkLF.faceCoef n
      (coefficients n (TrialPoly.chart Y q t)) (Θ z.1) (d z.2) (len I z.2) i) := by
    unfold MarkLF.faceCoef Uniform.Cubic.pair contract
    fun_prop
  have ni {ξ : Type} [Fintype ξ] (j : ξ → Coord p) :
      Measurable (fun z : (I → ℝ) × (I → ℝ) => ∫ w, MarkLF.noiseBlock Y
        (signDir s (Θ z.1)) (signDir s (d z.2)) (len I z.2) j w ∂sample ν n) := by
    have hf (j : Fin p) := HD44.Six.Counts.SparseRank.fit_meas Y j
    have hs (a b : Fin p) : Measurable (fun w => noiseSlot Y w a b) := by
      unfold noiseSlot gram weighted
      fun_prop
    have h : Measurable (fun z : ((I → ℝ) × (I → ℝ)) × Vec n =>
      MarkLF.noiseBlock Y (signDir s (Θ z.1.1)) (signDir s (d z.1.2))
        (len I z.1.2) j z.2) := by
      unfold MarkLF.noiseBlock Uniform.Cubic.pair signDir
      fun_prop
    exact (h.stronglyMeasurable.integral_prod_right' (ν:=sample ν n)).measurable

  unfold tileWave
  apply Measurable.mul
  · unfold prefactor Uniform.Cubic.pair
    fun_prop
  change Measurable (fun z : (I → ℝ) × (I → ℝ) =>
    MarkLF.lowerTaylor Y (signDir s (Θ z.1)) (signDir s (d z.2)) (len I z.2) ν
      (MarkLF.faceCoef n (coefficients n (TrialPoly.chart Y q t))
        (Θ z.1) (d z.2) (len I z.2)) faceLabels)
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

theorem innerDensity_meas (Y : Rows n p) (q t : ℝ) (s : Vec p) (mt : Measurable Θ)
    (ν : ProbabilityMeasure ℝ) (σ c₀ H : ℝ) :
    Measurable (fun x => innerDensity Y q t s (Θ x) (extendI I x) ν I σ c₀ H) :=
  ((inner_wave_meas Y q t s mt ν σ).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict ((Uniform.Cubic.outside n I c₀)ᶜ ∩ innerBall n I H))).measurable.div_const _

end HD44.Six.Counts.SparseRank.Tiles
