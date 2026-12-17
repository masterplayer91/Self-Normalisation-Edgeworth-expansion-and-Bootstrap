import HD44.TrialPolyReduction
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {q t M S B C α A η κ δ T : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n] {Y : Rows n p} {ξ : Vec n} {j : Fin p} {ω : Weights p C}

variable {f : Score p} {I : Finset (Fin p)} {D E : Rows n p}
open HD44.Six.Uniform.Cubic (faceThreshold shift Labels poly realized atomValue)

variable {s H K b ρ : ℝ}

open scoped ContDiff
variable {x₀ : Arr p} {r : ℝ} {wt : Weights p C}

open Steps Tilt.Jet
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
variable {ι : Type} [Fintype ι] {z : ι → ℝ}

variable {R g : E × ℝ → ℝ} {y : E × ℝ} {d : Frame (Option ι) (E × ℝ)}

theorem tangent_zero (R : E × ℝ → ℝ) (v : E) :
    tangent R v 0 = 0 := by
  funext a
  simp [tangent,horiz,vert,along,Pi.zero_def]

theorem vertical_tangent (R g : E × ℝ → ℝ) :
    tangent R 0 g = 0 := by
  funext a
  simp [tangent,horiz,vert,along]

theorem zero_tree (d : Frame (Option ι) (E × ℝ)) (y : E × ℝ) (R : E × ℝ → ℝ)
    (k : ℕ) (b : Bool) : d.tree y R k b 0 = 0 := by
  induction k generalizing b with
  | zero => simp [Frame.tree]
  | succ k ih => simp [Frame.tree,tangent_zero,ih]

/-- The pure vertical branch vanishes before the absolute derivative
estimate is applied. This retains a horizontal derivative even for fixed p. -/
theorem first_horizontal (hs : d.axis none = (0,t)) (h0 : d.mark = 0) :
    d.tree y R (k+1) true g =
      ∑ i : ι, d.tree y R k true (tangent R (d.axis (some i)).1 g) := by
  rw [Frame.tree,Fintype.sum_option]
  simp only [Frame.fee,h0,Pi.zero_apply,ite_true,zero_mul,add_zero,hs,vertical_tangent,
    zero_tree,zero_add]

def horizontal (d : Frame (Option ι) (E × ℝ)) (y : E × ℝ) (k : ℕ) (g : E × ℝ → ℝ) :=
  ∑ i : ι, d.cost y k true (along (d.axis (some i)) g)

def firstBudget (d : Frame (Option ι) (E × ℝ)) (y : E × ℝ) (k : ℕ)
    (A C : ℝ) (R g : E × ℝ → ℝ) :=
  Frame.loss A C k * (horizontal d y k g +
    ((3:ℝ)^k * ((3:ℝ)^k * Frame.invMajor A C k) * d.cost y (k+1) true g) *
      horizontal d y k R)

theorem horizontal_tree (hr : ContDiffAt ℝ ∞ R y) (nz : vert R y ≠ 0)
    (hs : d.axis none = (0,t)) (ht : t ≠ 0) (h0 : d.mark = 0)
    (hg : ContDiffAt ℝ ∞ g y)
    (ha : |(along (d.axis none) R y)⁻¹| ≤ A)
    (hc : d.cost y (k+1) true R ≤ C) :
    d.tree y R (k+1) true g ≤ firstBudget d y k A C R g := by
  have hn := (abs_nonneg _).trans ha
  have cn := (d.pos y _ _ _).trans hc
  have lp := Frame.loss_nn hn cn k
  have hq : along (d.axis none) R y ≠ 0 := by rw [d.axis_along y hs];exact mul_ne_zero ht nz
  have hin := d.cost_inv y (smooth_along hr (d.axis none)) hq ha k true
    ((d.component y k true R none).trans hc)
  rw [first_horizontal hs h0,firstBudget,horizontal,horizontal,mul_sum,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  have h := d.tree_bound y hr nz hs ht (tangent_smooth hr hg nz (d.axis (some i)).1)
    ha k true ((d.mono y k true _).trans hc)
  exact h.trans (mul_le_mul_of_nonneg_left
    (d.cost_tangent y hr nz hs ht hg true k hin (some i) (Or.inl rfl)) lp)

end HD44.Six.Counts.SparseRank.TrialPoly
