import HD44.WMoveTree
import HD44.WCutMove
import HD44.SComplete
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type} [Fintype ι]
open Osc.Cubic.Observed
open TrialPoly (pulse)
variable [NeZero n] [NeZero p]
variable {D : Rows p p} {x₀ : Slot p → ℝ} {j : Fin p} {a t s H J b r : ℝ}
  {W : Weights p C} {L : Fin k → Fin p → Params p} {diag : Bool}

theorem smooth_iterate {R g : E × ℝ → ℝ} {z : E × ℝ}
    (hr : ContDiffAt ℝ ∞ R z) (hg : ContDiffAt ℝ ∞ g z) (nz : vert R z ≠ 0) (vs : List E) :
    ContDiffAt ℝ ∞ (iterate R vs g) z := by
  induction vs generalizing g with
  | nil => exact hg
  | cons v vs ih => exact ih (tangent_smooth hr hg nz v)

theorem along_sum_const {g : ι → E → ℝ} {z : E} (hg : ∀ i, ContDiffAt ℝ ∞ (g i) z)
    (w : ι → ℝ) (v : E) :
    along v (fun y => ∑ i,w i * g i y) z = ∑ i,w i * along v (g i) z := by
  have h := HasFDerivAt.sum (u:=univ) (A:=fun i y => w i * g i y)
    (A':=fun i => w i • fderiv ℝ (g i) z)
    (fun i _ => ((hg i).differentiableAt (by simp)).hasFDerivAt.const_mul (w i))
  simp only [along,h.fderiv,ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]

/-- A single test against the signs of the endpoint differences permits
the same intermediate level for all words of the tensor. -/
theorem words_move (h : ∀ r, padded η r → Central n D q η T r)
    (pa : padded η a) (pt : padded η t) {g : ι → E × ℝ → ℝ} {u : E}
    (sm : ∀ r, padded η r → ∀ i, ContDiffAt ℝ ∞ (g i) (u,cut n D q r))
    (w : ι → ℝ) (wn : ∀ i, 0 ≤ w i)
    (bd : ∀ r, padded η r → (∑ i, w i * |along (0,q⁻¹) (g i) (u,cut n D q r)|) ≤ H) :
    (∑ i, w i * |g i (u,cut n D q t)-g i (u,cut n D q a)|) ≤
      Winner.inverseCost η T * H * |t-a| := by
  let δ := fun i => g i (u,cut n D q t)-g i (u,cut n D q a)
  let c := fun i => if 0 ≤ δ i then w i else -(w i)
  let f := fun y => ∑ i,c i * g i y
  have sf (r : ℝ) (pr : padded η r) : ContDiffAt ℝ ∞ f (u,cut n D q r) :=
    ContDiffAt.sum (fun i _ => contDiffAt_const.mul (sm r pr i))
  have df (r : ℝ) (pr : padded η r) : |along (0,q⁻¹) f (u,cut n D q r)| ≤ H := by
    unfold f
    rw [along_sum_const (sm r pr)]
    refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (bd r pr))
    apply sum_le_sum
    intro i _
    rw [abs_mul]
    unfold c
    split <;> simp [abs_of_nonneg (wn i)]
  refine le_trans ?_ (cut_move h pa pt sf df)
  refine le_trans ?_ (le_abs_self _)
  unfold f
  rw [←sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [←mul_sub]
  change w i * |δ i| ≤ c i * δ i
  unfold c
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (lt_of_not_ge ‹_›), mul_neg, neg_mul]

def tangentWord (P : RowLaw p) (n : ℕ) [NeZero n] (q : ℝ) (I : Finset (Fin p))
    (diag : Bool) (L : Fin k → Fin p → Params p) (u : Tuple p k) :=
  iterate (Canon.rank P n) (List.ofFn fun i => ((0 : Slot p → ℝ), (√(n:ℝ) / q) • L i (u i)))
    (Canon.gauss P n diag I)

theorem tangent_cost (n : ℕ) [NeZero n] (q : ℝ) (L : Fin k → Fin p → Params p)
    (j : Fin p) (sn : 0 ≤ s) (z : Canon.Full p) (diag : Bool) :
    (∑ u, price (pulse j s) u * |along (0,q⁻¹) (tangentWord P n q I diag L u) z|) ≤
      (Canon.axes n q L j s sn).vertTree z none (Canon.rank P n) k true (Canon.gauss P n diag I) := by
  let e := fun u : Tuple p k => fun i => (some (.inr (i,u i)) : Canon.Axis p k)
  have einj : Function.Injective e := by
    intro u v huv
    funext i
    simpa [e] using congrFun huv i
  let f := Canon.axes n q L j s sn
  rw [Frame.vertTree_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (subset_univ (univ.image e)) (fun u _ _ => mul_nonneg (add_nonneg zero_le_one
      (sum_nonneg fun i _ => f.fee_nn true (u i))) (abs_nonneg _)))
  rw [sum_image einj.injOn]
  exact le_rfl

end HD44.Six.Counts.SparseRank.Tilt.Jet
