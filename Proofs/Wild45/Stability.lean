import Mathlib.MeasureTheory.Integral.Indicator
import Wild45.Reference
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2600000
variable {q η a A r x b c d σ : ℝ} {n p:ℕ}


open Set
/-- A small change of the reference threshold cannot affect a positive
Gaussian mass in the limit. -/
theorem continuous_ref (R : Rule) (u : ℝ) : Continuous (reference R u) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let A := fun s : ℝ => {z | atVar R u z ≤ s}
  have m (s : ℝ) : MeasurableSet (A s) :=
    measurableSet_le (atVar_cont R u).measurable measurable_const
  have ae : ∀ᵐ z ∂N01, ∀ᶠ s in 𝓝 t, z ∈ A s ↔ z ∈ A t := by
    filter_upwards [atomless R u t] with z ne
    rcases lt_or_gt_of_ne ne with l|l
    · filter_upwards [le_mem_nhds l] with s hs
      exact iff_of_true hs l.le
    · filter_upwards [gt_mem_nhds l] with s hs
      exact iff_of_false (not_le.mpr hs) (not_le.mpr l)
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 t) (m t) m ae
  unfold ContinuousAt
  simp_rw [show reference R u = fun s => N01.real (A s) by funext s; exact reference_eq R u s]
  exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h

/-- Interior makes the set measurable even before uniformity in v has
been established. -/
def stable (R : Rule) (u t d : ℝ) :=
  interior {z | ∀ v : ℝ, |v-(1+u^2)| < d →
    (trajectory R u z v ≤ t ↔ atVar R u z ≤ t)}

theorem stable_at (R : Rule) (u t z : ℝ) (ne : atVar R u z ≠ t) :
    ∀ᶠ d in 𝓝[>] 0, z ∈ stable R u t d := by
  let s := 1+u^2
  let H := {p : ℝ × ℝ | trajectory R u p.1 p.2 ≤ t ↔ atVar R u p.1 ≤ t}
  have f : Tendsto (fun p : ℝ × ℝ => trajectory R u p.1 p.2) (𝓝 (z,s))
      (𝓝 (atVar R u z)) := traj_cont R u z
  have g : Tendsto (fun p : ℝ × ℝ => atVar R u p.1) (𝓝 (z,s)) (𝓝 (atVar R u z)) :=
    ((atVar_cont R u).comp continuous_fst).continuousAt
  have hm : H ∈ 𝓝 (z,s) := by
    rcases lt_or_gt_of_ne ne with l|l
    · filter_upwards [f.eventually (ge_mem_nhds l),g.eventually (ge_mem_nhds l)] with p hp hq
      exact iff_of_true hp hq
    · filter_upwards [f.eventually (lt_mem_nhds l),g.eventually (lt_mem_nhds l)] with p hp hq
      exact iff_of_false (not_le.mpr hp) (not_le.mpr hq)
  obtain ⟨U,hu,V,hv,sub⟩ := mem_nhds_prod_iff.mp hm
  obtain ⟨ρ,rp,hb⟩ := Metric.mem_nhds_iff.mp hv
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ge_mem_nhds rp)] with d hd
  apply mem_interior_iff_mem_nhds.mpr
  refine mem_of_superset hu ?_
  intro y hy v h
  exact sub (show (y,v) ∈ U ×ˢ V from ⟨hy,hb (by
    rw [Metric.mem_ball,Real.dist_eq];exact h.trans_le hd)⟩)

theorem boundary_mass (R : Rule) (u t : ℝ) :
    Tendsto (fun d => N01.real (stable R u t d)ᶜ) (𝓝[>] 0) (𝓝 0) := by
  have ae : ∀ᵐ z ∂N01, ∀ᶠ d in 𝓝[>] 0, z ∈ (stable R u t d)ᶜ ↔ z ∈ (∅ : Set ℝ) := by
    filter_upwards [atomless R u t] with z hz
    filter_upwards [stable_at R u t z hz] with d hd
    exact iff_of_false (not_not.mpr hd) (by simp)
  have m (d : ℝ) : MeasurableSet (stable R u t d)ᶜ := isOpen_interior.measurableSet.compl
  have h := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝[>] 0)
    MeasurableSet.empty m ae
  have q := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  simpa [Function.comp_def,measureReal_def] using q

end Wild45
#print axioms Wild45.continuous_ref
#print axioms Wild45.boundary_mass
