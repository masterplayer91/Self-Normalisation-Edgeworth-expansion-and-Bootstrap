import SelfNormalized.Section824RunSpan
import SelfNormalized.Section824RunProduct
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

variable {Ω : Type*} {d : ℕ} {B κ : ℝ}

theorem energy_nn (z : Fin d → ℝ) : 0 ≤ energy z := by unfold energy; positivity

/-- The frequency entering each actual multiplier row. Setting an omitted
row's frequency to zero omits its contribution in the product measure. -/
def retained (Y : Fin d → Ω → ℝ) (x : Fin n → Ω) (D : Finset (Fin n))
    (z : Fin d → ℝ) (k : Fin n) : ℝ :=
  if k ∈ D then 0 else projection Y z (x k)

def capFactor (d : ℕ) (B : ℝ) := min (B^2) (1/((d:ℝ)+1))

theorem capFactor_pos (d : ℕ) (Bp : 0 < B) : 0 < capFactor d B := by
  unfold capFactor
  positivity

/-- Relate one bounded row to its original untruncated projection. -/
theorem projection_scale (S : Set Ω) (Y : Fin d → Ω → ℝ) (Bp : 0 < B)
    (z : Fin d → ℝ) (x : Ω) :
    B^2 * projection (clipFeature S B Y) z x ^ 2 ≤ projection Y z x ^ 2 := by
  by_cases hx : x ∈ S
  · rw [←mul_pow]
    have eq : B * projection (clipFeature S B Y) z x = projection Y z x := by
      unfold projection
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [clipFeature,indicator_of_mem hx]
      field_simp
    rw [eq]
  · simp only [projection,clipFeature,indicator_of_not_mem hx,mul_zero,Finset.sum_const_zero,
      zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _

/-- Simultaneous linear-quadratic projection. The coefficient can be
entirely in the quadratic slot. -/
theorem cap_row (S : Set Ω) (Y : Fin d → Ω → ℝ) (Bp : 0 < B)
    (yb : ∀ x ∈ S, ∀ i, |Y i x| ≤ B) (s t : Fin d → ℝ) (x : Ω) :
    let F := clipFeature S B Y
    let E := energy s + energy t
    capFactor d B * min 1 E * (projection F s x ^ 2 + projection F t x ^ 2) ≤
      E * min 1 (projection Y s x ^ 2 + projection Y t x ^ 2) := by
  let F := clipFeature S B Y
  let E := energy s + energy t
  let X := projection F s x ^ 2 + projection F t x ^ 2
  let U := projection Y s x ^ 2 + projection Y t x ^ 2
  have en : 0 ≤ E := add_nonneg (energy_nn s) (energy_nn t)
  have xn : 0 ≤ X := by unfold X; positivity
  have up : X ≤ E * d := by
    unfold X E
    rw [add_mul]
    exact add_le_add (projection_le _ (clip_le_one S Bp Y yb) _ _)
      (projection_le _ (clip_le_one S Bp Y yb) _ _)
  have lo : B^2 * X ≤ U := by
    unfold X U
    rw [mul_add]
    exact add_le_add (projection_scale S Y Bp _ _) (projection_scale S Y Bp _ _)
  have m : capFactor d B*X ≤ E := by
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) xn).trans
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [up,en]
  have b : capFactor d B*X ≤ U :=
    (mul_le_mul_of_nonneg_right (min_le_left _ _) xn).trans lo
  change capFactor d B * min 1 E * X ≤ E * min 1 U
  rw [mul_right_comm, mul_min_of_nonneg _ _ en]
  have pos := mul_nonneg (capFactor_pos d Bp).le xn
  apply le_min
  · exact mul_le_mul m (min_le_left _ _) (by positivity) en
  · rw [mul_comm E U]
    exact mul_le_mul b (min_le_right _ _) (by positivity) (pos.trans b)

/-- A single design satisfying the Gram bound controls every quadratic
characteristic product on the retained rows, uniformly in frequency. -/
theorem cap_sum (S : Set Ω) (Y : Fin d → Ω → ℝ) (Bp : 0 < B)
    (yb : ∀ x ∈ S, ∀ i, |Y i x| ≤ B) {x : Fin n → Ω}
    (good : spans (clipFeature S B Y) κ x) (D : Finset (Fin n))
    (small : (D.card:ℝ)*d ≤ n*κ/2) (s t : Fin d → ℝ) :
    capFactor d B * ((n:ℝ)*κ/2) * min 1 (energy s + energy t) ≤
      ∑ k, min 1 (retained Y x D s k ^ 2 + retained Y x D t k ^ 2) := by
  let E := energy s + energy t
  let F := clipFeature S B Y
  let R := Finset.univ \ D
  let X := fun k => projection F s (x k) ^ 2 + projection F t (x k) ^ 2
  let U := fun k => min 1 (retained Y x D s k ^ 2 + retained Y x D t k ^ 2)
  have en : 0 ≤ E := add_nonneg (energy_nn s) (energy_nn t)
  have un (k) : 0 ≤ U k := by unfold U; positivity
  have low : (n:ℝ)*κ/2 * E ≤ ∑ k ∈ R, X k := by
    unfold E X
    rw [mul_add,Finset.sum_add_distrib]
    exact add_le_add (after_deletion _ (clip_le_one S Bp Y yb) good D small s)
      (after_deletion _ (clip_le_one S Bp Y yb) good D small t)
  change capFactor d B * ((n:ℝ)*κ/2) * min 1 E ≤ ∑ k, U k
  rcases en.eq_or_lt with eq | ep
  · rw [←eq, min_eq_right zero_le_one, mul_zero]
    exact Finset.sum_nonneg fun _ _ => un _
  apply le_of_mul_le_mul_right _ ep
  calc
    _ = capFactor d B * min 1 E * (n*κ/2 * E) := by ring
    _ ≤ capFactor d B * min 1 E * ∑ k ∈ R, X k :=
      mul_le_mul_of_nonneg_left low (mul_nonneg (capFactor_pos d Bp).le (by positivity))
    _ ≤ E * ∑ k ∈ R, U k := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k hk
      have h : k ∉ D := (Finset.mem_sdiff.mp hk).2
      simp only [U,retained,if_neg h]
      exact cap_row S Y Bp yb s t (x k)
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) (fun i _ _ => un i)) en

end SelfNormalized.TwoRunBounds
end
