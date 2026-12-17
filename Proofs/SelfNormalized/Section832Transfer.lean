import SelfNormalized.Section832Pair
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d Y : Ω → ℝ} {R C : ℝ}
set_option maxHeartbeats 1200000

variable {W : Ω → ι → ℝ} {r : ι → ℝ}

theorem pairs_integrable (wi : ∀ i j, i ≠ j → Integrable (fun x => W x i * W x j) μ) :
    Integrable (fun x => pairs (W x)) μ := by
  unfold pairs
  simp_rw [mul_sum]
  exact integrable_finset_sum _ (fun i _ => integrable_finset_sum _
    (fun j h => wi i j (mem_erase.mp h).1.symm))

theorem transfer (rp : 0 < R) (cn : 0 ≤ C) (di : Measurable d)
    (dc : ∀ x, d x ≤ 1)
    (wn : ∀ x i, 0 ≤ W x i) (rn : ∀ i, 0 ≤ r i) (budget : ∑ i, r i ≤ R)
    (wi : ∀ i j, i ≠ j → Integrable (fun x => W x i * W x j) μ)
    (small : μ.real (band d R) ≤ C*R)
    (one : ∀ i, μ.real {x | R < d x ∧ d x ≤ 2*W x i} ≤ 2*C*r i)
    (two : ∀ i j, i ≠ j → ∀ s, R ≤ s →
      (∫ x, (band d s).indicator (fun z => W z i * W z j) x ∂μ) ≤ C*s*r i*r j) :
    μ.real {x | d x ≤ ∑ i, W x i} ≤ 11*C*R := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/R)
  have g (j : ℕ) : (j:ℝ)+1 ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,Nat.cast_succ];linarith only [ih,Nat.cast_nonneg (α:=ℝ) j]
  have t : 1 ≤ 2^k*R := (div_le_iff₀ rp).mp (by linarith only [hk,g k])
  let Q := fun i => {x | R < d x ∧ d x ≤ 2*W x i}
  have q : μ.real (⋃ i, Q i) ≤ 2*C*R := by
    refine (measureReal_iUnion_fintype_le Q).trans ((sum_le_sum fun i _ => one i).trans ?_)
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left budget (by positivity)
  let Y := fun x => pairs (W x)
  have b : μ.real (annulus d Y R (2^k*R)) ≤ 8*C*R := by
    have h := scales rp cn di (pairs_integrable wi) (fun x => pairs_nn (wn x))
      (strip_sum di wi rn budget cn rp two) k le_rfl
    exact h.trans_eq (by field_simp;ring)
  have sub : {x | d x ≤ ∑ i, W x i} ⊆
      (band d R ∪ ⋃ i, Q i) ∪ annulus d Y R (2^k*R) := by
    intro x hx
    by_cases lo : d x ≤ R
    · exact Or.inl (Or.inl lo)
    have l := lt_of_not_ge lo
    rcases fork (wn x) (rp.trans l).le hx with ⟨i,u⟩|e
    · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i,l,u⟩))
    · exact Or.inr ⟨l,(dc x).trans t,e⟩
  refine (measureReal_mono sub).trans ((measureReal_union_le ..).trans ?_)
  exact (add_le_add ((measureReal_union_le ..).trans (add_le_add small q)) b).trans_eq (by ring)
#print axioms transfer
end OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
