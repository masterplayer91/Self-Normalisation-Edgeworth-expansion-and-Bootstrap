import SelfNormalized.Section832Cross
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
variable {ι Ω : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {d Y : Ω → ℝ} {R C : ℝ}
set_option maxHeartbeats 1200000

variable {W : Ω → ι → ℝ} {r : ι → ℝ}

theorem pairs_bound (rn : ∀ i, 0 ≤ r i) (budget : ∑ i, r i ≤ R) : pairs r ≤ R^2 := by
  have pos := sum_nonneg (s:=univ) (fun i _ => rn i)
  refine le_trans ?_ (pow_le_pow_left₀ pos budget 2)
  unfold pairs
  rw [sq,sum_mul]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (erase_subset ..) (fun j _ _ => rn j)) (rn i)

theorem sum_pairs (F : Ω → ι → ℝ)
    (pi : ∀ i j, i ≠ j → Integrable (fun x => F x i * F x j) μ)
    (pn : ∀i j, i ≠ j → (∫ x, F x i * F x j ∂μ) ≤ C * r i * r j) :
    Integrable (fun x => pairs (F x)) μ ∧
    (∫ x, pairs (F x) ∂μ) ≤ C*pairs r := by
  have e (x) : pairs (F x) = ∑ i, ∑ j ∈ univ.erase i, F x i * F x j := by
    unfold pairs; simp_rw [mul_sum]
  have h (i) (j) (m : j ∈ univ.erase i) := pi i j (mem_erase.mp m).1.symm
  have g (i) := integrable_finset_sum (univ.erase i) (h i)
  simp_rw [e]
  refine ⟨integrable_finset_sum _ (fun i _ => g i),?_⟩
  unfold pairs
  rw [integral_finset_sum _ (fun i _ => g i),mul_sum]
  apply sum_le_sum
  intro i _
  rw [integral_finset_sum _ (h i), ← mul_assoc, mul_sum]
  exact sum_le_sum fun j m => pn i j (mem_erase.mp m).1.symm

theorem strip_sum (di : Measurable d) (wi : ∀ i j, i ≠ j →
    Integrable (fun x => W x i * W x j) μ)
    (rn : ∀ i, 0 ≤ r i) (budget : ∑ i, r i ≤ R)
    (cn : 0 ≤ C) (rp : 0 < R)
    (two : ∀ i j, i ≠ j → ∀ s, R ≤ s →
      (∫ x, (band d s).indicator (fun z => W z i * W z j) x ∂μ) ≤ C*s*r i*r j)
    (s : ℝ) (rs : R ≤ s) :
    (∫ x, (band d s).indicator (fun z => pairs (W z)) x ∂μ) ≤ C*s*R^2 := by
  let A := band d s
  have am : MeasurableSet A := measurableSet_le di measurable_const
  let F := fun x i => A.indicator (fun z => W z i) x
  have u (i j) : (fun x => F x i*F x j) = A.indicator (fun x => W x i*W x j) := by
    ext x;by_cases h : x ∈ A <;> simp [F,h]
  have v : A.indicator (fun z => pairs (W z)) = fun x => pairs (F x) := by
    ext x; by_cases h : x ∈ A <;> simp [pairs,F,h]
  have h := sum_pairs (μ:=μ) (C:=C*s) (r:=r) F
    (fun i j l => by rw [u];exact (wi i j l).indicator am)
    (fun i j l => by rw [show (∫ x, F x i * F x j ∂μ) =
      ∫ x, A.indicator (fun z => W z i*W z j) x ∂μ by rw [u]];exact two i j l s rs)
  change (∫ x, A.indicator (fun z => pairs (W z)) x ∂μ) ≤ _
  rw [v]
  exact h.2.trans (mul_le_mul_of_nonneg_left (pairs_bound rn budget)
    (mul_nonneg cn (rp.le.trans rs)))
#print axioms strip_sum
end OrdinaryWildThreeHalves.AdaptiveSieve.Crossing
