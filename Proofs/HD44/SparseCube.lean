import HD44.LastLayer
import HD44.RankRemainder
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

omit [NeZero p] [NeZero n] in
theorem no_tie (sy : safe Y) (u : ℝ) :
    ∀ᵐ z ∂(stdPi (Fin n)), ∀ j, |linCol Y j z| ≠ u := by
  apply ae_all_iff.mpr
  intro j
  have m : Measurable (linCol Y j) := by unfold linCol;fun_prop
  have zero (v : ℝ) : ∀ᵐ z ∂(stdPi (Fin n)), linCol Y j z ≠ v := by
    have e : ∀ᵐ x ∂(stdPi (Fin n)).map (linCol Y j), x ≠ v := by
      rw [col_law Y j (sy j),ae_iff];simp
      exact gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero (measure_singleton v)
    exact (ae_map_iff (p:=fun x : ℝ => x ≠ v) m.aemeasurable (measurableSet_singleton v).compl).mp e
  filter_upwards [zero u,zero (-u)] with z hz hn
  rcases le_total 0 (linCol Y j z) with h|h
  · rwa [abs_of_nonneg h]
  rw [abs_of_nonpos h]; exact fun he => hn (neg_eq_iff_eq_neg.mp he)

omit [NeZero p] [NeZero n] in
theorem hits_cont (sy : safe Y) (I : Finset (Fin p)) :
    Continuous (fun u => hits Y u I) := by
  let D := fun u => {z | ∀ j ∈ I, u < |linCol Y j z|}
  have dm (u) : MeasurableSet (D u) := by
    unfold D; simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((show Measurable (linCol Y j) by unfold linCol; fun_prop).abs)
  have eq (u) : hits Y u I =
      ∫ z,(D u).indicator (fun _ => (1:ℝ)) z ∂(stdPi (Fin n)) := by
    rw [integral_indicator_const _ (dm u),smul_eq_mul,mul_one];rfl
  simp_rw [eq]
  apply continuous_iff_continuousAt.mpr
  intro u
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun v => (measurable_const.indicator (dm v)).aestronglyMeasurable
  · apply Eventually.of_forall; intro v; apply Eventually.of_forall; intro z
    by_cases hz : z ∈ D v <;> simp [hz]
  · exact integrable_const _
  · filter_upwards [no_tie sy u] with z hz
    have stab : ∀ᶠ v in 𝓝 u, ∀ j, (v < |linCol Y j z| ↔ u < |linCol Y j z|) := by
      apply eventually_all.mpr
      intro j
      rcases lt_or_gt_of_ne (hz j) with h|h
      · filter_upwards [lt_mem_nhds h] with v hv
        exact iff_of_false (not_lt.mpr hv.le) (not_lt.mpr h.le)
      · filter_upwards [gt_mem_nhds h] with v hv
        exact iff_of_true hv h
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [stab] with v hv
    have he : z ∈ D v ↔ z ∈ D u := by simp only [D,Set.mem_setOf_eq,hv]
    by_cases hu : z ∈ D u <;> simp [he,hu]

def sparse (Y : Rows n p) (u : ℝ) := partialSum (hits Y u) univ (order n p)

omit [NeZero p] [NeZero n] in
theorem sparse_cont (sy : safe Y) : Continuous (sparse Y) := by
  unfold sparse partialSum layer
  exact continuous_finset_sum _ fun k _ => continuous_const.mul
    (continuous_finset_sum _ fun I _ => hits_cont sy I)

/-- Uniform over all levels above the lower chart and over all fitted arrays
satisfying the deterministic scatter condition. -/
theorem sparse_error (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (cl : closeGram P M 4 Y) (r : Regime n p M κ) (qu : q ≤ u) :
    |cubeRank Y u - sparse Y u| ≤ fee M K T κ * goalRate n p :=
  (bonferroni (r.valid law.std cl) u r.pos).trans (last_cost mn kp ku law loc cl r qu)

end SparseRank
end Counts
end HD44.Six
