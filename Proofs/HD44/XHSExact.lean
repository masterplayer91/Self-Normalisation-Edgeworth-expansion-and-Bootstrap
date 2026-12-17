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

theorem sum1 {α : Type} [Fintype α] (b : (Fin 1 → α) → ℂ) :
    ∑ t,b t = ∑ i,b ![i] := by
  rw [←(Equiv.funUnique (Fin 1) α).symm.sum_comp b]
  apply sum_congr rfl
  intro i _
  congr 1
  funext j
  fin_cases j
  rfl

theorem sum2 {α : Type} [Fintype α] (b : (Fin 2 → α) → ℂ) :
    ∑ t,b t = ∑ i,∑ j,b ![i,j] := by
  have h := (finTwoArrowEquiv α).symm.sum_comp b
  rw [Fintype.sum_prod_type] at h
  exact h.symm

def weighted (c : ℂ) (L : Slot p → ℂ) (Q : Slot p → Slot p → ℂ) (v : Tuple p → ℂ)
    (l : ℕ) := ∑ w : Fin l → Tuple p, (∏ i,v (w i))*approx c L Q l w

theorem weighted_zero : weighted c L Q v 0 = c := by
  simp [weighted,approx]

theorem weighted_one : weighted c L Q v 1 =
    (∑ i,v (.inl ![i])*L i) + ∑ i,∑ j,v (.inr (.inl ![i,j]))*(Q i j+Q j i) := by
  rw [weighted,sum1,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [approx,Fin.prod_univ_one,Matrix.cons_val_zero,single,mul_zero,sum_const_zero,add_zero]
  rw [sum1,sum2]
  rfl

theorem weighted_two : weighted c L Q v 2 =
    2*(∑ i,∑ j,v (.inl ![i])*v (.inl ![j])*Q i j) := by
  have h (b : (Fin 2 → Slot p) ⊕ (Fin 3 → Slot p)) (a : Tuple p) :
      paired Q (.inr b) a = 0 := by cases a <;> rfl
  rw [weighted,sum2,Fintype.sum_sum_type]
  simp only [approx,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,h,mul_zero,
    sum_const_zero,add_zero]
  simp_rw [Fintype.sum_sum_type]
  simp only [paired,mul_zero,sum_const_zero,add_zero]
  rw [sum1]
  simp_rw [sum1]
  simp only [Matrix.cons_val_zero,mul_add,sum_add_distrib]
  rw [two_mul]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
end HighSum

end HD44.Six.Counts.SparseRank.Pop
