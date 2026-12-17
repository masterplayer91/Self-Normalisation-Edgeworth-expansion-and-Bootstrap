import Wild45.Targets
import Wild45.Mixture
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


/- In dimension one, both the fitted Gaussian correlation and its
zero-scatter fallback are [1]. The CDF in each run is therefore G. -/
def G (t : ℝ) := N01.real {z | |z| ≤ t}
def rank (x : Rows n 1) := G (maximum .absolute x)

theorem G_mono : Monotone G :=
  fun _ _ h => measureReal_mono (fun _ hz => le_trans hz h)
theorem rank_meas : Measurable (rank (n:=n)) :=
  G_mono.measurable.comp (measurable_maximum .absolute)

def rankCDF (ν : ProbabilityMeasure ℝ) (x : Rows n 1) (t : ℝ) :=
  (sample ν n).real {w | rank (weighted x w) ≤ t}
def rankCut (ν : ProbabilityMeasure ℝ) (x : Rows n 1) (a : ℝ) :=
  sInf {t | a ≤ rankCDF ν x t}

theorem rank_cdf_meas (ν : ProbabilityMeasure ℝ) (t : ℝ) :
    Measurable (fun x : Rows n 1 => rankCDF ν x t) := by
  have mw : Measurable (fun z : Rows n 1 × (Fin n → ℝ) => weighted z.1 z.2) := by
    unfold weighted
    fun_prop
  exact (measurable_measure_prodMk_left (ν:=sample ν n)
    (measurableSet_le (rank_meas.comp mw) (measurable_const (a:=t)))).ennreal_toReal

theorem rank_cut_meas (ν : ProbabilityMeasure ℝ) (ap : 0 < a) (au : a ≤ 1) :
    Measurable (fun x : Rows n 1 => rankCut ν x a) := by
  apply measurable_of_Iio
  intro t
  have e : (fun x : Rows n 1 => rankCut ν x a) ⁻¹' Set.Iio t =
      ⋃ q : ℚ, {x | (q : ℝ) < t ∧ a ≤ rankCDF ν x q} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_setOf_eq]
    have ne : {s | a ≤ rankCDF ν x s}.Nonempty := by
      refine ⟨1, ?_⟩
      have u : {w | rank (weighted x w) ≤ 1} = Set.univ :=
        Set.eq_univ_of_forall fun w => measureReal_le_one
      simpa [rankCDF, u] using au
    have lb : BddBelow {s | a ≤ rankCDF ν x s} := by
      refine ⟨0, fun s hs => ?_⟩
      by_contra! sn
      have z : {w | rank (weighted x w) ≤ s} = ∅ :=
        Set.eq_empty_of_subset_empty (fun w hw => False.elim (not_le.mpr
          (sn.trans_le (show 0 ≤ rank (weighted x w) from measureReal_nonneg)) hw))
      change a ≤ rankCDF ν x s at hs
      simp [rankCDF, z, not_le.mpr ap] at hs
    constructor
    · intro h
      obtain ⟨s,hs,st⟩ := exists_lt_of_csInf_lt ne h
      obtain ⟨q,sq,qt⟩ := exists_rat_btwn st
      exact ⟨q,qt, le_trans hs (measureReal_mono (fun _ hw => le_trans hw sq.le))⟩
    · rintro ⟨q,qt,h⟩
      exact (csInf_le lb (show (q:ℝ) ∈ {s | a ≤ rankCDF ν x s} from h)).trans_lt qt
  rw [e]
  apply MeasurableSet.iUnion
  intro q
  by_cases e : (q:ℝ) < t
  · simpa only [e,true_and] using
      measurableSet_le (measurable_const (a:=a)) (rank_cdf_meas (n:=n) ν q)
  · simp [e]

inductive Rule where
  | single (T : Target) (ν : ProbabilityMeasure ℝ)
  | doubleFit (T : Target) (ν : ProbabilityMeasure ℝ)
  | twoRun (ν₁ ν₂ : ProbabilityMeasure ℝ)

/-- Fixed scalar dimension. The double fit re-centers at both levels.
Only the two-run procedure multiplies raw rows. -/
def event (R : Rule) (η a : ℝ) (n : ℕ) : Set (Rows n 1) :=
  match R with
  | .single T ν => {x | wildSingle ν T x a}
  | .doubleFit T ν => {x | wildDouble ν T x η a}
  | .twoRun ν₁ ν₂ => {x | rank x ≤ (8 * rankCut ν₁ x a - 5 * rankCut ν₂ x a) / 3}

theorem event_meas (R : Rule) (ep : 0 < η) (eu : η < 1/2)
    (ha : a ∈ Set.Icc η (1-η)) (n : ℕ) : MeasurableSet (event R η a n) := by
  have ap := ep.trans_le ha.1
  have au : a ≤ 1 := ha.2.trans (by linarith)
  cases R with
  | single T ν =>
    exact measurableSet_le (measurable_maximum T)
      (cutoff_meas T ν (measurable_const (a:=a)) (fun _ => ap) (fun _ => au))
  | doubleFit T ν => exact coverage_meas T ν ep (by linarith) a
  | twoRun ν₁ ν₂ =>
    exact measurableSet_le rank_meas
      (((measurable_const.mul (rank_cut_meas ν₁ ap au)).sub
        (measurable_const.mul (rank_cut_meas ν₂ ap au))).div_const 3)

end Wild45
#print axioms Wild45.event_meas
