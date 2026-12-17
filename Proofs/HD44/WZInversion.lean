import HD44.WZInversionShift
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical Matrix
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction
open Matrix
open Uniform.Cubic (On extendI selectSigns select_abs)
open Winner (freq)
set_option maxHeartbeats 2400000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ : ℝ}
open Gauss

theorem base_shift (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (m : I → ℝ) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    Integrable (fun x => baseDensity Y I κ u (x-m)) ∧
    (∫ x in E, baseDensity Y I κ u (x-m)) =
      (freq n).real {z | signedMap Y I (selectSigns I u) *ᵥ z + m ∈ E} := by
  have ma : MeasurableSet {x | x + m ∈ E} := me.preimage (measurable_id.add_const m)
  obtain ⟨hi,h⟩ := base_set mn kp law r cl io u ma
  refine ⟨?_,Eq.trans ?_ h⟩
  · simp only [sub_eq_add_neg]
    exact memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hi).comp_measurePreserving (measurePreserving_add_right volume (-m)))
  rw [←integral_indicator me,←integral_indicator ma,
    ←integral_add_right_eq_self (E.indicator (fun x => baseDensity Y I κ u (x-m))) m]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases hx : x+m ∈ E <;> simp [hx]

theorem wave_shift_set (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (m : I → ℝ) {E : Set (I → ℝ)} (me : MeasurableSet E) :
    (∫ x in E, ((∫ v, gaussianWave Y I κ u x v * Complex.exp (Uniform.Cubic.pair
      (∑ j : I,canonicalTilt Y I (selectSigns I u) κ x j * m j) (∑ j : I,v j*m j))) /
        ((2*Real.pi:ℝ):ℂ)^I.card).re) =
      (freq n).real {z | signedMap Y I (selectSigns I u) *ᵥ z + m ∈ E} := by
  simp_rw [wave_shift mn kp law r cl io u,Complex.ofReal_re]
  exact (base_shift mn kp law r cl io u m me).2

theorem wave_shift_orthant (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (r : Regime n p M κ) (cl : closeGram P M 4 (trim Y)) (io : I.card ≤ order n p)
    (u : I → Bool) (m : I → ℝ) (y : Vec p) :
    (∫ x in Uniform.Cubic.orthant I y, ((∫ v, gaussianWave Y I κ u x v *
      Complex.exp (Uniform.Cubic.pair (∑ j : I,canonicalTilt Y I (selectSigns I u) κ x j * m j)
        (∑ j : I,v j*m j))) / ((2*Real.pi:ℝ):ℂ)^I.card).re) =
      (freq n).real {z | ∀ j : I, y j < selectSigns I u j *
        (∑ i,z i*trim Y i j)/√(n:ℝ) + m j} := by
  rw [wave_shift_set mn kp law r cl io u m (Uniform.Cubic.orthant_meas I y)]
  simp only [Uniform.Cubic.orthant,Set.mem_setOf_eq,Pi.add_apply,projection]

end HD44.Six.Counts.SparseRank.Tiles
