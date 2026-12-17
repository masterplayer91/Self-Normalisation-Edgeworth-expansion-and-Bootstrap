import HD44.GJetWords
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

def wordFactor : ℝ := 8^6

theorem word_price (ne : I.Nonempty) (hk : k ≤ 6) (an : 0 ≤ A) :
    (2+k*(I.card:ℝ))^k * cover (table F q) A I ≤ cover (table F q) (wordFactor*A) I := by
  have a (j : ℕ) : 2 + 6*(j+1) ≤ 8^(j+1) := by
    induction j with
    | zero => decide
    | succ j ih =>
      rw [pow_succ]
      omega
  have n : 2 + k*I.card ≤ 8^I.card := by
    have e := ne.card_pos
    refine le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right I.card hk) 2) ?_
    cases h : I.card with
    | zero => omega
    | succ j => exact a j
  have x : (2:ℝ)+k*(I.card:ℝ) ≤ 8^I.card := by exact_mod_cast n
  have y := (pow_le_pow_left₀ (by positivity) x k).trans
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 8)) hk)
  rw [←pow_mul,mul_comm I.card 6, pow_mul] at y
  refine (mul_le_mul_of_nonneg_right y (cover_nn (table_nn F q) an I)).trans_eq ?_
  rw [wordFactor,cover,cover,mul_pow ((8:ℝ)^6) A, mul_assoc]

theorem empty_plain (D : Rows m p) (q s u : ℝ) (L : Fin k → Fin p → Params p)
    (F : Mat p) (A : ℝ) :
    plain q s L (directDiag D ∅) u ≤ cover (table F q) A ∅ ∧
    plain q s L (direct D ∅) u ≤ cover (table F q) A ∅ := by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  have c : cover (table F q) A ∅ = 1 := by simp [cover,joint_eq,measureReal_univ_eq_one]
  have a : directDiag D ∅ = (fun _ => 1) := by
    funext x
    simp [directDiag,hits,measureReal_univ_eq_one]
  have b : direct D ∅ = (fun _ => 1) := by
    funext x
    simp [direct,event,measureReal_univ_eq_one]
  have hc : plain q s L (fun _ => 1) u = 1 := by
    unfold plain
    cases k with
    | zero => simp [Frame.cost]
    | succ k =>
      have e (v : Params p × ℝ) : along v (fun _ => (1:ℝ)) = (fun _ => 0) := by
        funext x; simp [along]
      simp [Frame.cost,e,Frame.zero_cost]
  rw [a,b,c,hc]
  simp

def WordFaces (n : ℕ) [NeZero n] (D : Rows m p) (q α s : ℝ)
    (L : Fin k → Fin p → Params p) (F : Mat p) (A : ℝ) :=
  ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    WordBound I q s L (cut n D q α) (directDiag D I) k (cover (table F q) A I) ∧
    WordBound I q s L (cut n D q α) (direct D I) k (cover (table F q) A I)

theorem words_plain (an : 0 ≤ A) (sl : SingleLane L) (hk : k ≤ 6)
    (h : WordFaces n D q α s L F A) : PlainFaces n D q α s L F (wordFactor*A) := by
  intro I hi
  by_cases ne : I.Nonempty
  · obtain ⟨u,v⟩ := h I ne hi
    exact ⟨(word_cost sl (diag_depends D I) u).trans (word_price ne hk an),
      (word_cost sl (direct_depends D I) v).trans (word_price ne hk an)⟩
  · rw [not_nonempty_iff_eq_empty.mp ne]
    exact empty_plain D q s (cut n D q α) L F _

end HD44.Six.Counts.SparseRank.Tilt.Jet
