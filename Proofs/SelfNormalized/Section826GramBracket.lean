import SelfNormalized.Section826GramCube
import SelfNormalized.Section825RunBracket
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (liftIndices)
set_option maxHeartbeats 1200000
variable {n p : ℕ}


variable [NeZero n] [NeZero p] {c U d J B b v : ℝ} {m : ℕ}

/-- It suffices to approximate the rectangle on a deterministic box of
scatter increments. Only global one-sided bounds are needed outside the
box. No regularity condition on the distribution of the weights is used. -/
theorem cubeBrackets_of_movingCube (x : Rows n p) (ν : ProbabilityMeasure ℝ)
    (bp : 0 < b) (bu : b < 1)
    {μ : Measure (RankPlane p)} [SigmaFinite μ] {g f : RankPlane p → ℂ}
    (wg : spectralWeight μ c m n U g) (wf : spectralWeight μ c m n U f)
    (lo : v - B * sixthWidth x ≤ prediction μ g ν x)
    (hi : prediction μ f ν x ≤ v + B * sixthWidth x)
    (localBounds : ∀ z : RankPlane p, (∀ j k, |z.2 (quadraticSlot j k)| < d) →
      (synthesis μ g z).re ≤ (movingCube x b).indicator (fun _ => (1:ℝ)) z ∧
      (movingCube x b).indicator (fun _ => (1:ℝ)) z ≤ (synthesis μ f z).re)
    (outside : ∀ z : RankPlane p, (∃ j k, d ≤ |z.2 (quadraticSlot j k)|) →
      (synthesis μ g z).re ≤ J ∧ 1 ≤ (synthesis μ f z).re + J) :
    CubeBrackets c U m d J B x ν b v := by
  classical
  refine ⟨μ, inferInstance, g, f, wg, wf, lo, hi, ?_⟩
  intro w E j
  let z := observedPlane x w
  have hit : w ∈ E ↔ z ∈ movingCube x b := rawRank_le_iff_movingCube x w bp bu
  by_cases bad : w ∈ scatterBad x d
  · obtain ⟨l,h⟩ := outside z ((scatterBad_iff_plane x w d).mp bad)
    have eq : j = J := indicator_of_mem bad _
    rw [eq]
    by_cases e : w ∈ E
    · rw [indicator_of_mem e]
      exact ⟨l.trans (le_add_of_nonneg_left zero_le_one),h⟩
    rw [indicator_of_not_mem e, zero_add]
    exact ⟨l, zero_le_one.trans h⟩
  have small : ∀ j k, |z.2 (quadraticSlot j k)| < d :=
    fun i k => lt_of_not_ge fun h => bad ((scatterBad_iff_plane x w d).mpr ⟨i,k,h⟩)
  have eq : j = 0 := indicator_of_not_mem bad _
  have val : E.indicator (fun _ => (1:ℝ)) w = (movingCube x b).indicator (fun _ => (1:ℝ)) z := by
    by_cases e : w ∈ E
    · rw [indicator_of_mem e, indicator_of_mem (hit.mp e)]
    rw [indicator_of_not_mem e, indicator_of_not_mem (mt hit.mpr e)]
  rw [eq,val,add_zero,add_zero]
  exact localBounds z small

#print axioms cubeBrackets_of_movingCube
end SelfNormalized.TwoRunBounds
end
