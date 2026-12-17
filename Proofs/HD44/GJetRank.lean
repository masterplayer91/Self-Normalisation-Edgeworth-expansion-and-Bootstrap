import HD44.GJetAdditive
import HD44.GJetDual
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

def face (F : Mat p) (q A : ℝ) (J : Fin p → ℝ) (I : Finset (Fin p)) :=
  (1 + ∑ j ∈ I,J j) * cover (table F q) A I

def incidenceCost (F : Mat p) (q A : ℝ) :=
  OrdinaryWildThreeHalves.AdaptiveSieve.coeff (fun _ => 1) (cover (table F q) A)

/-- The rank charges can be paid for with dimension-free total weight. -/
theorem incidence_sum (ku : 0 < K) (law : Laws P M κ K β ρ) (fac : Factor P F)
    (loc : Location n p q T) (an : 0 ≤ A) :
    ∑ j,incidenceCost F q A j ≤ Counts.price K T (2*A) := by
  simpa [incidenceCost] using label_budget ku law fac loc le_rfl an
    (a:=fun _ => 1) (B:=2) (C:=1) (by norm_num) zero_le_one (by
      intro k
      rw [mul_one,one_mul]
      exact_mod_cast (Nat.lt_two_pow_self (n:=k)).le)

theorem face_sum (ku : 0 < K) (law : Laws P M κ K β ρ) (fac : Factor P F)
    (loc : Location n p q T) (an : 0 ≤ A) (hj : ∀ j,0 ≤ J j)
    (hd : ∑ j,incidenceCost F q A j * J j ≤ 1) :
    (∑ l ∈ range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard l,
      face F q A J I) ≤ Counts.price K T A + 1 := by
  have a := (levels_cover (table_nn F q) an univ (order n p)).trans
    (generating_bound ku law fac loc le_rfl an)
  have b := (all_tolls (u:=fun _ => (1:ℝ)) (fun _ => zero_le_one) hj
    (cover_nn (table_nn F q) an) univ (order n p)).trans hd
  simp only [face,add_mul,one_mul,sum_add_distrib]
  simpa only [layer,toll,one_mul] using add_le_add a b

theorem incidence_dual (hj : ∀ j,0 ≤ J j) (hd : Dual W I J)
    (hw : ∀ j,incidenceCost F q A j ≤ W.w j) : ∑ j,incidenceCost F q A j * J j ≤ 1 := by
  refine le_trans ?_ hd
  apply sum_le_sum
  intro j _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left ((hw j).trans
    (le_add_of_nonneg_right (by split <;> norm_num))) (hj j)

theorem rank_budget {ι : Type} [Fintype ι] (d : Frame ι (Params p × ℝ))
    (h : Central n D q η T α) (k : ℕ) (ku : 0 < K) (law : Laws P M κ K β ρ)
    (fac : Factor P F) (loc : Location n p q T) (an : 0 ≤ A) (hj : ∀ j,0 ≤ J j)
    (hd : ∑ j,incidenceCost F q A j * J j ≤ 1)
    (hc : ∀ I : Finset (Fin p), I.card ≤ order n p →
      d.cost (0,cut n D q α) k true (directDiag D I) ≤ face F q A J I) :
    d.cost (0,cut n D q α) k true (rankFn n D) ≤ Counts.price K T A + 1 := by
  refine (rank_by_diagonal d h k true).trans (le_trans ?_ (face_sum ku law fac loc an hj hd))
  exact sum_le_sum fun l hl => sum_le_sum fun I hi => hc I
    ((mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hl)))

end HD44.Six.Counts.SparseRank.Tilt.Jet
