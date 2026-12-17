import HD44.XHSDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
variable {l N : ℕ} [NeZero p]
namespace HighSum
variable {c : ℂ} {L : Slot p → ℂ} {Q : Slot p → Slot p → ℂ}
    {M : ∀ (ι : Type) [Fintype ι], (ι → Slot p) → ℂ}
    {w : Fin l → Tuple p} {v : Tuple p → ℂ}

theorem close_two (hn : 3 ≤ N) (hm : OnlySmall c L Q M N R C) (a b : Tuple p) :
    let w := ![a,b]
    ‖M _ (place w) - paired Q a b‖ ≤ R * exp (C * Fintype.card (Marks w)) := by
  have h := hm _ ((marks_bounds ![a,b]).2.trans
    (Nat.mul_le_mul_left _ (show 2 ≤ N by omega))) (place ![a,b])
  rcases a with x|x|x <;> rcases b with y|y|y
  · let w : Fin 2 → Tuple p := ![.inl x,.inl y]
    let i : Marks w := ⟨0,⟨0,by simp [w,arity]⟩⟩
    let j : Marks w := ⟨1,⟨0,by simp [w,arity]⟩⟩
    have e : i ≠ j := by simp [i,j]
    exact h.2.2.1 i j (univ_double i j (by rw [show w = ![.inl x,.inl y] from rfl,marks_two]; rfl) e) e
  all_goals
    simp only [paired,sub_zero]
    exact h.2.2.2 (by rw [marks_two]; norm_num [arity])

theorem close (hn : 3 ≤ N) (hm : OnlySmall c L Q M N R C) (hl : l < N)
    (w : Fin l → Tuple p) :
    ‖M _ (place w) - approx c L Q l w‖ ≤ R*exp (C*Fintype.card (Marks w)) := by
  have h := hm _ ((marks_bounds w).2.trans (Nat.mul_le_mul_left _ hl.le)) (place w)
  match l with
  | 0 =>
    have em : (univ : Finset (Marks w)) = ∅ := by
      rw [←card_eq_zero,card_univ]
      exact Nat.eq_zero_of_le_zero (marks_bounds w).2
    exact h.1 em
  | 1 =>
    have e : w = (fun _ => w 0) := by funext i;fin_cases i;rfl
    rw [e]
    exact close_one hn hm _
  | 2 =>
    have e : w = ![w 0,w 1] := by funext i;fin_cases i <;>rfl
    rw [e]
    exact close_two hn hm _ _
  | k+3 =>
    rw [approx,sub_zero]
    exact h.2.2.2 ((show 3 ≤ k+3 by omega).trans (marks_bounds w).1)

theorem word_bound (cn : 0 ≤ C) (rn : 0 ≤ R)
    (hn : 3 ≤ N) (hm : OnlySmall c L Q M N R C) (hl : l < N)
    (w : Fin l → Tuple p) :
    ‖M _ (place w) - approx c L Q l w‖ ≤ R * exp (3*C)^l := by
  apply (close hn hm hl w).trans
  apply mul_le_mul_of_nonneg_left _ rn
  rw [←Real.exp_nat_mul,Real.exp_le_exp]
  have h : (Fintype.card (Marks w) : ℝ) ≤ 3 * (l : ℝ) := by exact_mod_cast (marks_bounds w).2
  convert mul_le_mul_of_nonneg_left h cn using 1
  ring
end HighSum

end HD44.Six.Counts.SparseRank.Pop
