import HD44.XRRestrict
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


open TrialPoly (Coord covar)
variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ} {R e : ℝ}
variable {c : ℂ} {L g : Slot p → ℂ} {Q h : Slot p → Slot p → ℂ}
variable {g₀ : Coord p → ℂ} {h₀ : Coord p → Coord p → ℂ}

namespace Row
theorem weighted_sum {w y : α → ℂ} (yn : 0 ≤ K) (m : ∑ i, ‖w i‖ ≤ H)
    (h : ∀ i, ‖y i‖ ≤ K) :
    ‖∑ i,w i*y i‖ ≤ H*K := by
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right m yn))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem support {f : β → α} {A D : α → Prop}
    (cov : ∀ z : α → ℂ, (∑ s, if A s then z s else 0) = ∑ i,z (f i))
    (pure : ∀ i, A (f i))
    {w L : α → ℂ} {y : β → ℂ}
    (hn : 0 ≤ H) (ep : 0 ≤ e) (eu : e ≤ 1) (rn : 0 ≤ R)
    (m : ∑ i, ‖w (f i)‖ ≤ H)
    (a : ∑ i, ‖w (f i) - y i‖ ≤ H*e^2)
    (b : ∑ s, (if D s then ‖w s‖ else 0) ≤ H*e)
    (l : ∀ s, ‖L s‖ ≤ if A s then R*e^2 else if D s then R*e^3 else 0) :
    ‖(∑ s,w s * L s) - ∑ i,y i * L (f i)‖ ≤ 2*H*R*e^4 ∧
    ‖∑ i,y i * L (f i)‖ ≤ 2*H*R*e^2 := by
  have lp (i) : ‖L (f i)‖ ≤ R*e^2 := by simpa only [pure i,if_true] using l (f i)
  refine ⟨?_,(weighted_sum (by positivity) (l1_close hn ep eu m a) lp).trans_eq (by ring)⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ i,w (f i)*L (f i)) _).trans ?_
  have lq : ‖(∑ s,w s*L s) - ∑ i,w (f i)*L (f i)‖ ≤ H*e*(R*e^3) := by
    rw [←cov (fun s => w s*L s),←sum_sub_distrib]
    refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right b (by positivity)))
    rw [sum_mul]
    apply sum_le_sum
    intro s _
    by_cases h : A s
    · simp only [if_pos h,sub_self,norm_zero]
      split_ifs <;> positivity
    · rw [if_neg h,sub_zero,norm_mul]
      have ll := l s
      rw [if_neg h] at ll
      by_cases j : D s
      · rw [if_pos j] at ll ⊢
        exact mul_le_mul_of_nonneg_left ll (norm_nonneg _)
      · rw [if_neg j] at ll ⊢
        simpa using mul_le_mul_of_nonneg_left ll (norm_nonneg (w s))
  refine le_trans (add_le_add lq ?_) (le_of_eq (show H*e*(R*e^3)+H*e^2*(R*e^2) = _ by ring))
  rw [←sum_sub_distrib]
  simp_rw [←sub_mul]
  exact weighted_sum (by positivity) a lp
end Row

end HD44.Six.Counts.SparseRank.Pop
