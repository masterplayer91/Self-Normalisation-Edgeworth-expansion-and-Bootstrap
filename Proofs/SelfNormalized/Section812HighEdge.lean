/-
  The higher-order Edgeworth corrections summed over the sieve at full dimension (order-`d`
  analogue of `corrSum_edge`): `corrSum S highCJ k` equals the full-dimension higher-order term
  `highFull S = ∫ (edgeρd − edgeρ) · 1{∀ j ∈ S, Vⱼ < s}` up to the level-`(k+2)` Bonferroni
  tail `highTail` (`corrSum_high`). With it the width of `inner_lin_d` is bounded by the
  full-dimension fluctuation `|highFull − κH|` plus `highTail` (`innerLinWd_le`).
-/
import SelfNormalized.Section812W3LinD

open Real Finset MeasureTheory ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant

variable {n p : ℕ}

/-- The higher-order row weight `edgeρd − edgeρ`. -/
def highW (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Fin n → ℝ × ℝ) : ℝ := edgeρd ν d x - edgeρ ν x

theorem highW_integrable (ν : ProbabilityMeasure ℝ) (d : ℕ) :
    Integrable (highW (n := n) ν d)
      (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
  (edgeρd_integrable d).sub edgeρ_integrable

theorem highCJ_eq (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (J : Finset (Fin p)) :
    highCJ ν d y s J = ∫ x, highW ν d x * exInd (fullV ν y s) s J x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) := by
  unfold highCJ highCorr
  rw [← integral_indicator ((gaussVec_measurable ν _ _) (orthant_measurable _))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [highW, exInd]
  have hiff : x ∈ gaussVec ν (liftA y (enumJ J)) (liftR y (enumJ J) s) ⁻¹' orthant (fun _ => s) ↔
      ∀ j ∈ J, s ≤ fullV ν y s x j := by
    rw [forall_mem_enum J (fun j => s ≤ fullV ν y s x j)]
    simp only [Set.mem_preimage, orthant, Set.mem_setOf_eq]
    rfl
  by_cases h : ∀ j ∈ J, s ≤ fullV ν y s x j
  · rw [if_pos h, Set.indicator_of_mem (hiff.mpr h), mul_one]
  · rw [if_neg h, Set.indicator_of_not_mem (fun hm => h (hiff.mp hm)), mul_zero]

/-- The full-dimension higher-order correction: no retained column exceeds `s`. -/
def highFull (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p)) : ℝ :=
  ∫ x, highW ν d x * noneInd (fullV ν y s) s S x
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- The level-`(k+2)` Bonferroni tail of the higher-order corrections. -/
def highTail (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ) (S : Finset (Fin p))
    (k : ℕ) : ℝ :=
  ∑ J ∈ S.powersetCard (k + 2), ∫ x, |highW ν d x| * exInd (fullV ν y s) s J x
    ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))

/-- **Sieve of higher-order corrections = full-dimension term up to the Bonferroni tail.** -/
theorem corrSum_high (ν : ProbabilityMeasure ℝ) (d : ℕ) (y : Rows n p) (s : ℝ)
    (S : Finset (Fin p)) (k : ℕ) :
    |corrSum S (highCJ ν d y s) k - highFull ν d y s S| ≤ highTail ν d y s S k := by
  have h := corrSum_tail (Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1))
    (highW_integrable ν d) (gaussVec_measurable ν (liftA y id) (liftR y id s)) s S k
  have he : highCJ ν d y s = fun J => ∫ x, highW ν d x * exInd (fullV ν y s) s J x
      ∂(Measure.pi fun _ : Fin n => (gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    funext (highCJ_eq ν d y s)
  rw [he]; exact h

variable {m : ℕ}

/-- **Width of the order-`d` inner linearization** in full-dimension terms. -/
theorem innerLinWd_le (ν : ProbabilityMeasure ℝ) (d : ℕ) (x : Rows n (m + 1)) (c t : ℝ) (k : ℕ)
    (H κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (κE κH g : ℝ) (hg : 0 < g) (w : Vec n) :
    innerLinWd ν d x c t k H κX κY κE κH g w ≤
      innerLinW ν x c t k H κX κY κE g w +
        (|highFull ν d (resample x w) t (keepColumns c (resample x w)) - κH| +
          highTail ν d (resample x w) t (keepColumns c (resample x w)) k) / g := by
  unfold innerLinWd
  refine add_le_add_left (div_le_div_of_nonneg_right ?_ hg.le) _
  have h := corrSum_high ν d (resample x w) t (keepColumns c (resample x w)) k
  calc _ = |(corrSum (keepColumns c (resample x w)) (highCJ ν d (resample x w) t) k -
          highFull ν d (resample x w) t (keepColumns c (resample x w))) +
        (highFull ν d (resample x w) t (keepColumns c (resample x w)) - κH)| := by ring_nf
    _ ≤ _ := by
      refine (abs_add _ _).trans ?_
      linarith

end Section811
end OrdinaryWildThreeHalves
