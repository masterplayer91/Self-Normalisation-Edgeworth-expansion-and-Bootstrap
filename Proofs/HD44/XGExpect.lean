import HD44.XGContinuity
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

variable {Ω E Y : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
  [ProperSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [NormedAddCommGroup Y] [ProperSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Ω → E} {R : ℝ}

theorem param_int (μ : Measure Ω) [IsProbabilityMeasure μ] (mz : Measurable Z)
    (bz : ∀ w, ‖Z w‖ ≤ R) {f : E × Y → ℂ} (cf : Continuous f) (y : Y) :
    Integrable (fun w => f (Z w,y)) μ := by
  have c : Continuous (fun a => f (a,y)) := cf.comp (continuous_id.prodMk continuous_const)
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) R).exists_bound_of_continuousOn c.continuousOn
  exact (integrable_const C).mono' (c.measurable.comp mz).aestronglyMeasurable
    (Eventually.of_forall fun z => hC _ (by simpa [Metric.mem_closedBall] using bz z))

theorem param_cont (μ : Measure Ω) [IsProbabilityMeasure μ] (mz : Measurable Z)
    (bz : ∀ w, ‖Z w‖ ≤ R) {f : E × Y → ℂ} (cf : Continuous f) :
    Continuous (fun y => ∫ w, f (Z w,y) ∂μ) := by
  rw [continuous_iff_continuousAt]
  intro y
  obtain ⟨C,hC⟩ := ((isCompact_closedBall (0:E) R).prod (isCompact_closedBall y 1)).exists_bound_of_continuousOn cf.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (μ:=μ)
    (F:=fun y w => f (Z w,y)) (f:=fun w => f (Z w,y)) (fun _ => C)
    (Eventually.of_forall fun a => (param_int μ mz bz cf a).aestronglyMeasurable)
    ?_ (integrable_const _) ?_
  · filter_upwards [Metric.closedBall_mem_nhds y zero_lt_one] with a ha
    exact ae_of_all _ fun w => hC (Z w,a) ⟨by simpa [Metric.mem_closedBall] using bz w,ha⟩
  exact ae_of_all _ fun w =>
    (show Continuous (fun a => f (Z w,a)) from cf.comp (continuous_const.prodMk continuous_id)).continuousAt

def clipPair (n : ℕ) (z : Vec p × Vec p) := (popDirection n z.1,popDirection n z.2)
theorem clipPair_meas (n p : ℕ) : Measurable (clipPair (p:=p) n) :=
  ((popDirection_meas n p).comp measurable_fst).prodMk ((popDirection_meas n p).comp measurable_snd)
theorem clipPair_bound (n : ℕ) [NeZero n] (z : Vec p × Vec p) : ‖clipPair n z‖ ≤ 1/Dsize n p :=
  max_le (Tilt.clip_norm n z.1) (Tilt.clip_norm n z.2)

theorem probeScalar_cont (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p) (q t : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) : Continuous (probeScalar n P F q t I κ u) := by
  let ν := (P:Measure (Vec p))
  exact ((continuous_const.mul
    (param_cont ν (popDirection_meas n p) (Tilt.clip_norm n) (scalar4_cont n P F q t I κ u))).add
    (continuous_const.mul
      (param_cont (ν.prod ν) (clipPair_meas n p) (clipPair_bound n)
        (scalar33_cont n P F q t I κ u)))).sub
          (continuous_const.mul (scalar22_cont n P F q t I κ u))

theorem popWave_cont (n : ℕ) [NeZero n] (P : RowLaw p) (F : Mat p) (q t : ℝ)
    (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) :
    Continuous (Function.uncurry (popWave n P F q t I κ u)) :=
  (gaussianWave_cont P I κ u).mul (probeScalar_cont n P F q t I κ u)

end HD44.Six.Counts.SparseRank.Pop
