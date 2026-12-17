import HD44.XHSBound
import HD44.XHSExact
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

theorem weighted_eq (hn : 3 ≤ N) :
    (∑ l ∈ range N, weighted c L Q v l / (l.factorial : ℂ)) =
      contraction c L Q (fun i => v (.inl ![i])) (fun i j => v (.inr (.inl ![i,j]))) := by
  rw [←sum_subset (s₁:=range 3) (s₂:=range N) (range_mono hn)]
  · rw [sum_range_succ,sum_range_succ,sum_range_succ,range_zero,sum_empty]
    norm_num only [zero_add,Nat.reduceAdd]
    rw [weighted_zero,weighted_one,weighted_two]
    norm_num [Nat.factorial,contraction]
    ring
  · intro l _ h
    have g : 3 ≤ l := le_of_not_gt (mt mem_range.mpr h)
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' g
    simp [weighted,approx]

theorem layer (cn : 0 ≤ C) (rn : 0 ≤ R)
    (hn : 3 ≤ N) (ha : ∑ t,‖v t‖ ≤ A) (hm : OnlySmall c L Q M N R C) (hl : l < N) :
    ‖(∑ w : Fin l → Tuple p, (∏ i,v (w i))*M _ (place w)) - weighted c L Q v l‖ ≤
      R * (A*exp (3*C))^l := by
  rw [weighted,←sum_sub_distrib]
  simp_rw [←mul_sub]
  refine (norm_sum_le ..).trans ?_
  have h (w : Fin l → Tuple p) :
      ‖(∏ i,v (w i)) * (M _ (place w) - approx c L Q l w)‖ ≤
      (∏ i,‖v (w i)‖) * (R*exp (3*C)^l) := by
    rw [norm_mul,norm_prod]
    exact mul_le_mul_of_nonneg_left (word_bound cn rn hn hm hl w) (by positivity)
  refine (sum_le_sum fun w _ => h w).trans ?_
  rw [←sum_mul,←Fintype.prod_sum (fun (_ : Fin l) i => ‖v i‖),prod_const,
    card_univ,Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ha l)
    (by positivity : 0 ≤ R*exp (3*C)^l)).trans_eq ?_
  rw [mul_pow];ring
end HighSum

theorem contract_sum (c : ℂ) (L : Slot p → ℂ) (Q : Slot p → Slot p → ℂ)
    (M : ∀ (ι : Type) [Fintype ι], (ι → Slot p) → ℂ)
    (N : ℕ) (f : Tuple p → ℂ) {A C R : ℝ}
    (an : 0 ≤ A) (cn : 0 ≤ C) (rn : 0 ≤ R) (hn : 3 ≤ N) (ha : ∑ t,‖f t‖ ≤ A)
    (hm : ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 3*N → ∀ j : ι → Slot p,
      let B := R*exp (C*Fintype.card ι)
      (univ = (∅ : Finset ι) → ‖M ι j - c‖ ≤ B) ∧
      (∀ i, univ = {i} → ‖M ι j - L (j i)‖ ≤ B) ∧
      (∀ i l, univ = {i,l} → i ≠ l → ‖M ι j - (Q (j i) (j l)+ Q (j l) (j i))‖ ≤ B) ∧
      (3 ≤ Fintype.card ι → ‖M ι j‖ ≤ B)) :
    ‖(∑ l ∈ range N,(∑ w : Fin l → Tuple p,(∏ i,f (w i))*M _ (place w)) / (l.factorial:ℂ)) -
      contraction c L Q (fun i => f (.inl ![i])) (fun i j => f (.inr (.inl ![i,j])))‖ ≤
        R*exp (A*exp (3*C)) := by
  rw [←HighSum.weighted_eq hn,←sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg
    (by positivity : 0 ≤ A*exp (3*C)) N) rn)
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  rw [←sub_div,norm_div,Complex.norm_natCast,←mul_div_assoc]
  exact div_le_div_of_nonneg_right (HighSum.layer cn rn hn ha hm (mem_range.mp hl))
    (by positivity)

end HD44.Six.Counts.SparseRank.Pop
