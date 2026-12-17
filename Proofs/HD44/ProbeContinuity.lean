import HD44.DiagonalDelta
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

set_option linter.unusedSectionVars false

variable {D : Rows m p}

theorem hits_at (sy : safe D) (u : ℝ) (I : Finset (Fin p)) :
    ContinuousAt (fun W : Rows m p => hits W u I) D := by
  let S := fun W : Rows m p => {z | ∀ j ∈ I, u < |linCol W j z|}
  have sm (W : Rows m p) : MeasurableSet (S W) := by
    unfold S; simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_lt measurable_const ((show Measurable (linCol W j) by unfold linCol; fun_prop).abs)
  have eq (W : Rows m p) : hits W u I =
      ∫ z,(S W).indicator (fun _ => (1:ℝ)) z ∂(stdPi (Fin m)) := by
    rw [integral_indicator_const _ (sm W),smul_eq_mul,mul_one];rfl
  simp_rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun W => (measurable_const.indicator (sm W)).aestronglyMeasurable
  · apply Eventually.of_forall; intro W; apply Eventually.of_forall; intro z
    by_cases hz : z ∈ S W <;> simp [hz]
  · exact integrable_const _
  · filter_upwards [no_tie sy u] with z hz
    have stab : ∀ᶠ W in 𝓝 D, ∀ j, (u < |linCol W j z| ↔ u < |linCol D j z|) := by
      apply eventually_all.mpr
      intro j
      have hc : ContinuousAt (fun W : Rows m p => |linCol W j z|) D := by
        apply ContinuousAt.abs
        unfold linCol
        apply ContinuousAt.div
        · apply Continuous.continuousAt;apply continuous_finset_sum;intros;fun_prop
        · unfold columnNorm;apply Continuous.continuousAt;apply Continuous.sqrt;apply continuous_finset_sum;intros;fun_prop
        · exact sy j
      rcases lt_or_gt_of_ne (hz j) with h|h
      · filter_upwards [hc.eventually (gt_mem_nhds h)] with W hw
        exact iff_of_false (not_lt.mpr (le_of_lt hw)) (not_lt.mpr h.le)
      · filter_upwards [hc.eventually (lt_mem_nhds h)] with W hw
        exact iff_of_true hw h
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [stab] with W hw
    have he : z ∈ S W ↔ z ∈ S D := by simp only [S,Set.mem_setOf_eq,hw]
    by_cases hu : z ∈ S D <;> simp [he,hu]

theorem cdf_at (sy : safe D) (u : ℝ) (n : ℕ) :
    ContinuousAt (fun W : Rows m p => cdfAt n W u) D := by
  unfold ContinuousAt cdfAt partialSum layer
  exact tendsto_finset_sum _ fun i _ => tendsto_const_nhds.mul
    (tendsto_finset_sum _ fun I _ => hits_at sy u I)

theorem safe_near (sy : safe D) : ∀ᶠ W in 𝓝 D, safe W := by
  apply eventually_all.mpr
  intro j
  have cont : ContinuousAt (fun W : Rows m p => columnNorm W j) D := by
    unfold columnNorm;apply Continuous.continuousAt; apply Continuous.sqrt;apply continuous_finset_sum;intros;fun_prop
  exact cont.eventually (eventually_ne_nhds (sy j))

theorem stable_diagonal (sy : safe D)
    (low : cdfAt n D q < a) (qu : q < u) (high : a < cdfAt n D u) :
    ∀ᶠ W in 𝓝 D, tally n (diagonal n W q a) = a := by
  filter_upwards [safe_near sy, (cdf_at sy q n).eventually (gt_mem_nhds low),
    (cdf_at sy u n).eventually (lt_mem_nhds high)] with W sw l h
  exact (cut_eq sw (le_of_lt l) ⟨u,qu,h⟩).2

theorem Control.stable (ctrl : Control Y q η T δ) (pa : padded η a) :
    ∀ᶠ W in 𝓝 Y, tally n (diagonal n W q a) = a := by
  let t := q + Winner.span η T + 1
  have ep := ctrl.gate.ep
  have sp := Winner.span_pos ep ctrl.gate.tp
  have qp := ctrl.gate.qp
  have qt : q < t := by unfold t;linarith
  have l : sparse Y q < a := by
    linarith only [ep,pa.1,ctrl.gate.low,ctrl.size,(abs_le.mp (ctrl.bound q le_rfl)).1]
  apply stable_diagonal ctrl.gate.safeX l qt
  change a < sparse Y t
  by_contra! h
  have u := ctrl.gate.range qt.le (by
    linarith only [h,pa.2,ctrl.size,(abs_le.mp (ctrl.bound t qt.le)).2])
  unfold t at u
  nlinarith

theorem perturb_zero (Y : Rows n p) (i : Fin n) : perturb Y i 0 = Y := by
  funext r j
  simp [perturb]

theorem perturb_cont (Y : Rows n p) (i : Fin n) : Continuous (perturb Y i) := by
  apply continuous_pi; intro r;apply continuous_pi;intro j
  by_cases h : r = i
  · simp only [perturb,h,if_true];fun_prop
  · simp only [perturb,if_neg h];fun_prop

theorem Control.stencil (ctrl : Control Y q η T δ) (pa : padded η a) (i : Fin n) :
    ∀ᶠ k in atTop, diagDelta Y q a i k =
      fun I => (2*(mesh k)^2)⁻¹ * (diagNode Y q a i (2*mesh k) I -
        2*diagNode Y q a i (mesh k) I + diagNode Y q a i 0 I) := by
  have v : Tendsto (perturb Y i) (𝓝 0) (𝓝 Y) := by
    simpa only [perturb_zero] using (perturb_cont Y i).tendsto 0
  have th : Tendsto (fun k => 2*mesh k) atTop (𝓝 0) := by
    simpa using mesh_zero.const_mul 2
  have h0 : tally n (diagNode Y q a i 0) = a := by
    rw [diagNode,perturb_zero];exact ctrl.diagonal_sum pa
  filter_upwards [(v.comp mesh_zero).eventually (ctrl.stable pa),
    (v.comp th).eventually (ctrl.stable pa)] with k h1 h2
  exact if_pos ⟨h0,h1,h2⟩

end SparseRank
end Counts
end HD44.Six
