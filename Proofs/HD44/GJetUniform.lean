import HD44.GJetRank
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
variable {m n p k : ℕ} {D : Rows m p} {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {F : Mat p} {q η T α M κ K β ρ δ A B C : ℝ}
variable {x y : Vec p}

variable [NeZero m] [NeZero n] [NeZero p]


variable {L : Fin k → Fin p → Params p} {J : Fin p → ℝ} {s : ℝ}
variable {W : Weights p C} {H r : ℝ} {c : Tuple p k → ℝ} {τ : Tuple p k → Term p}

open OrdinaryWildThreeHalves.AdaptiveSieve (toll all_tolls)

namespace Frame

theorem inv_mono (ha : 0 ≤ A) (hb : 0 ≤ B) (h : B ≤ C) (k : ℕ) :
    invMajor A B k ≤ invMajor A C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have a := inv_nn ha hb k
    have b := inv_nn ha (hb.trans h) k
    rw [invMajor,invMajor]
    gcongr

theorem loss_mono (ha : 0 ≤ A) (hb : 0 ≤ B) (h : B ≤ C) (k : ℕ) :
    loss A B k ≤ loss A C k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have a := inv_nn ha hb k
    have b := inv_nn ha (hb.trans h) k
    have c := loss_nn ha hb k
    have e := loss_nn ha (hb.trans h) k
    have hc := hb.trans h
    have d := inv_mono ha hb h k
    rw [loss,loss]
    gcongr

end Frame

def factor (η T K A : ℝ) (k : ℕ) :=
  Frame.loss (Winner.inverseCost η T) (Counts.price K T A + 1) k

/-- Fixed-threshold estimates for individual sets, without the quantile
or any derivatives of the rank. -/
def Faces (n : ℕ) [NeZero n] (D : Rows m p) (q α s : ℝ) (J : Fin p → ℝ)
    (hJ : ∀ j,0 ≤ J j) (L : Fin k → Fin p → Params p) (F : Mat p) (A : ℝ) :=
  ∀ I : Finset (Fin p), I.card ≤ order n p →
    (axes q s L J hJ).cost (0,cut n D q α) k true (directDiag D I) ≤ face F q A J I ∧
    (axes q s L J hJ).cost (0,cut n D q α) k true (direct D I) ≤ face F q A J I

theorem uniform_bound (h : Central n D q η T α) (ku : 0 < K)
    (law : Laws P M κ K β ρ) (fac : Factor P F) (loc : Location n p q T)
    (an : 0 ≤ A) (hj : ∀ j,0 ≤ J j) (hd : ∑ j,incidenceCost F q A j * J j ≤ 1)
    (hc : Faces n D q α s J hj L F A) (hi : I.card ≤ order n p) :
    atLevel n D q α η T s J hj L (directDiag D I) ≤ factor η T K A k * face F q A J I ∧
    atLevel n D q α η T s J hj L (direct D I) ≤ factor η T K A k * face F q A J I := by
  let d := axes q s L J hj
  let z := ((0:Params p),cut n D q α)
  have ha := (abs_nonneg _).trans (axes_slope h hj s L)
  have hb := d.pos z k true (rankFn n D)
  have hr := rank_budget d h k ku law fac loc an hj hd (fun i e => (hc i e).1)
  have m := Frame.loss_mono ha hb hr k
  have p0 := Frame.loss_nn ha (hb.trans hr) k
  exact ⟨mul_le_mul m (hc I hi).1 (d.pos z k true _) p0,
    mul_le_mul m (hc I hi).2 (d.pos z k true _) p0⟩

theorem face_dual (an : 0 ≤ A) (hj : ∀ j,0 ≤ J j) (hd : Dual W I J) :
    face F q A J I ≤ 2 * cover (table F q) A I := by
  have a : ∑ j ∈ I, J j ≤ 1 := by
    have e : ∑ j ∈ I,J j = ∑ j,J j * (if j ∈ I then 1 else 0) := by simp [mul_ite,←sum_filter]
    rw [e]
    exact le_trans (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (W.nn j)) (hj j)) hd
  exact mul_le_mul_of_nonneg_right (by linarith : 1 + ∑ j ∈ I,J j ≤ 2)
    (cover_nn (table_nn _ _) an I)

end HD44.Six.Counts.SparseRank.Tilt.Jet
