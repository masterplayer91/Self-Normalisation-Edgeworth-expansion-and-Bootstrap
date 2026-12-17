import HD44.TrialPolyUniform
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

/-- Positive-order branches whose leading direction is horizontal. A mark
can fall on that first edge or on any one of the descendant edges. -/
def markedHorizontal (d : Frame (Option ι) (E × ℝ)) (z : E × ℝ) (k : ℕ)
    (g : E × ℝ → ℝ) :=
  ∑ i : ι, (d.cost z k true (along (d.axis (some i)) g) +
    d.fee true (some i) * d.cost z k false (along (d.axis (some i)) g))

theorem markedHorizontal_nn (d : Frame (Option ι) (E × ℝ)) (z : E × ℝ) (k : ℕ)
    (g : E × ℝ → ℝ) : 0 ≤ markedHorizontal d z k g :=
  sum_nonneg fun _ _ => add_nonneg (d.pos z _ _ _)
    (mul_nonneg (d.fee_nn _ _) (d.pos z _ _ _))

theorem marked_tree {d : Frame (Option ι) (E × ℝ)}
    (hr : ContDiffAt ℝ ∞ R z) (nz : vert R z ≠ 0)
    (hs : d.axis none = (0,t)) (ht : t ≠ 0) (hg : ContDiffAt ℝ ∞ g z)
    (ha : |(along (d.axis none) R z)⁻¹| ≤ A)
    (hc : d.cost z (k+1) true R ≤ C) :
    d.tree z R (k+1) true g ≤ Frame.loss A C k * (markedHorizontal d z k g +
      scaleFactor A C k * d.cost z (k+1) true g * markedHorizontal d z k R) := by
  have hn := (abs_nonneg _).trans ha
  have cn := (d.pos z _ _ _).trans hc
  have lp := Frame.loss_nn hn cn k
  have hq : along (d.axis none) R z ≠ 0 := by rw [d.axis_along z hs]; exact mul_ne_zero ht nz
  have hin := d.cost_inv z (smooth_along hr (d.axis none)) hq ha k true
    ((d.component z k true R none).trans hc)
  have h (i : ι) (e : Bool) :
      d.tree z R k e (tangent R (d.axis (some i)).1 g) ≤
        Frame.loss A C k * (d.cost z k e (along (d.axis (some i)) g) +
          scaleFactor A C k * d.cost z (k+1) true g * d.cost z k e (along (d.axis (some i)) R)) := by
    have he : e = true ∨ e = false := by cases e <;> simp
    have hh := d.tree_bound z hr nz hs ht (tangent_smooth hr hg nz (d.axis (some i)).1)
      ha k e (((d.smaller z he _ _).trans (d.mono z k true _)).trans hc)
    exact hh.trans (mul_le_mul_of_nonneg_left
      (d.cost_tangent z hr nz hs ht hg true k hin (some i) he) lp)
  rw [Frame.tree,Fintype.sum_option,markedHorizontal,markedHorizontal,mul_sum,
    ←sum_add_distrib,mul_sum]
  simp only [hs,vertical_tangent,zero_tree,mul_zero,zero_add]
  apply sum_le_sum
  intro i _
  exact (add_le_add (h i true) (mul_le_mul_of_nonneg_left (h i false) (d.fee_nn _ _))).trans_eq
    (by ring)

end HD44.Six.Counts.SparseRank.TrialPoly
