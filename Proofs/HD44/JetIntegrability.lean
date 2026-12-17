import HD44.ProbeDerivatives
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq likelihood translated_mass)
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false

namespace Tilt
variable {m : ℕ}

open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair
variable {n p : ℕ} {D : Rows m p} {I J : Finset (Fin p)}
variable {l l₀ a b c x y : Vec p}

variable [NeZero p] [NeZero m] [NeZero n] {q η T α : ℝ}

theorem clip_norm (n : ℕ) [NeZero n] (x : Vec p) :
    ‖popDirection n x‖ ≤ 1 / Dsize n p := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  rw [Real.norm_eq_abs,popDirection,abs_div,abs_of_pos (Real.sqrt_pos.mpr np)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr np)).mpr
  unfold core
  split
  · rw [abs_zero]; positivity
  next he =>
    exact (le_of_not_gt he).trans_eq (by unfold cutoff;ring)

theorem bounded_integral {Ω E : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [ProperSpace E] [MeasurableSpace E] [BorelSpace E] (μ : Measure Ω) [IsFiniteMeasure μ]
    {X : Ω → E} {f : E → ℝ} {r : ℝ}
    (mx : Measurable X) (b : ∀ z, ‖X z‖ ≤ r) (cf : Continuous f) :
    Integrable (fun z => f (X z)) μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) r).exists_bound_of_continuousOn cf.continuousOn
  exact (integrable_const C).mono' (cf.measurable.comp mx).aestronglyMeasurable
    (Eventually.of_forall fun z => hC _ (by simpa [Metric.mem_closedBall] using b z))

theorem Central.integrable (h : Central n D q η T α) (P : RowLaw p)
    (I : Finset (Fin p)) :
    Integrable (fun x => fourth n q α D (popDirection n x) I) (P : Measure (Vec p)) ∧
    Integrable (fun z : Vec p × Vec p =>
      pairedThird n q α D (popDirection n z.1) (popDirection n z.2) I)
      ((P : Measure (Vec p)).prod (P : Measure (Vec p))) := by
  refine ⟨bounded_integral _ (popDirection_meas n p) (clip_norm n) (h.fourth_cont I),?_⟩
  let X : Params p → Params p := fun z => (popDirection n z.1,popDirection n z.2)
  have mx : Measurable X := ((popDirection_meas n p).comp measurable_fst).prodMk
    ((popDirection_meas n p).comp measurable_snd)
  have b (z) : ‖X z‖ ≤ 1 / Dsize n p := by
    rw [Prod.norm_def]
    exact max_le (clip_norm n z.1) (clip_norm n z.2)
  exact bounded_integral _ mx b (h.paired_cont I)

theorem pop_derivatives {F : Mat p} (h : Central n (rowsOf F) q η T α) (P : RowLaw p)
    (hi : I.card ≤ order n p) :
    popJet P n F q α I =
      (n:ℝ)*(∫ x, d4 n q α (rowsOf F) (popDirection n x) I ∂(P : Measure (Vec p))) +
      ((n:ℝ)^2/2) * (∫ z, d33 n q α (rowsOf F) (popDirection n z.1)
        (popDirection n z.2) I ∂((P : Measure (Vec p)).prod (P : Measure (Vec p)))) := by
  simp only [popJet,h.fourth_eq,h.paired_eq,truncateAt,if_pos hi]

end Tilt

end HD44.Six.Counts.SparseRank
