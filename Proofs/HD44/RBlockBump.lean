import HD44.RBlockBumpScale
import HD44.TrialPolyFloor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}
variable {x₀ : Arr p}

open Block

/-- A dimension-free fourth-order bound for the normalized covariance perturbation.
Only the fixed lower bound on the central level enters the constant. -/
def bumpPrice (T : ℝ) := 1 + |gramCharge (levelFloor T)|

theorem bumpPrice_one (T : ℝ) : 1 ≤ bumpPrice T := le_add_of_nonneg_right (abs_nonneg _)

lemma bumpEntry_form (Y D : Rows n p) (x₀ : Arr p) (r q : ℝ) (i j : Fin p) :
    (fun u => bumpEntry Y D x₀ r q u i j) = fun u => q^2 *
      ((scaledGram Y D x₀ r i j +
       (fun _ : Spec p => -(gram D i j / (columnNorm D i * columnNorm D j)))) u) := by
  funext u
  simp only [scaledGram,normalGram,bumpEntry,bump,Matrix.of_apply,Pi.add_apply,Pi.mul_apply]
  ring

theorem bumpEntry_smooth (eq : scatterAt Y x₀ = gram D) (sd : safe D)
    (rp : 0 < r) (q : ℝ) (i j : Fin p) :
    ContDiffAt ℝ ∞ (fun u => bumpEntry Y D x₀ r q u i j) (0,r) := by
  exact (contDiffAt_const.mul (bump_smooth eq sd rp i j)).div_const _

theorem bump_bare (eq : scatterAt Y x₀ = gram D) (sd : safe D)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (cp : 0 < levelFloor T) (cq : levelFloor T ≤ q) (qr : q ≤ r)
    (vs : List (Option (Coord p))) (len : vs.length ≤ 4) (i j : Fin p) :
    |jet (vs.map (stretched n p q)) (fun u => bumpEntry Y D x₀ r q u i j) (0,r)| ≤
      bumpPrice T := by
  have qp := cp.trans_le cq
  have rp := qp.trans_le qr
  have h := scaledGram_price eq sd nl cp cq qr i j
  by_cases ne : vs.map (stretched n p q) = []
  · rw [ne,jet]
    simp only [bumpEntry,bump_zero eq sd rp,Matrix.zero_apply,mul_zero,zero_div,abs_zero]
    exact zero_le_one.trans (bumpPrice_one T)
  have good : ∀ a ∈ vs.map (stretched n p q), axis n p q a := by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨v,rfl⟩
  have jh := h.coeff _ ne good (by simpa using len)
  let d : Spec p → ℝ := fun _ => -(gram D i j / (columnNorm D i * columnNorm D j))
  have ds : ContDiffAt ℝ ∞ d (0,r) := contDiffAt_const
  rw [bumpEntry_form,Level.times_const (f:=scaledGram Y D x₀ r i j + d) (h.smooth.add ds),
    Level.add h.smooth ds]
  unfold d
  rw [Level.const ne,add_zero,abs_mul,abs_of_pos (sq_pos_of_pos qp)]
  refine (mul_le_mul_of_nonneg_left jh (sq_nonneg q)).trans ?_
  rw [mul_div_cancel₀ _ (sq_pos_of_pos qp).ne']
  exact (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)

theorem bump_bound (eq : scatterAt Y x₀ = gram D) (sd : safe D)
    (nl : ∀ i, (n:ℝ)/2 ≤ gram D i i) (loc : Location n p q T) (qr : q ≤ r)
    (vs : List (Option (Coord p))) (len : vs.length ≤ 4) (i j : Fin p) :
    |jet (vs.map (stretched n p q)) (fun u => bumpEntry Y D x₀ r q u i j) (0,r)| ≤
      bumpPrice T :=
  bump_bare eq sd nl (level_pos loc.Ap) (location_lower loc) qr vs len i j

end HD44.Six.Counts.SparseRank.TrialPoly
