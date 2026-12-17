/-
  A square factor of the (possibly singular) lift covariance: `A' = √(liftCovG)` (Mathlib's
  `PosSemidef.sqrt`), so that `Σ_m A'_{jm} A'_{lm} = liftCovG_{jl}`. The blockwise comparison only
  needs this factor (never a nonsingular one).
-/
import SelfNormalized.Section814BlockInner

open Real MeasureTheory ProbabilityTheory Set Finset Matrix

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

theorem liftCovG_symm (ν : ProbabilityMeasure ℝ) (y : Rows n p) (s : ℝ) (j l : Fin p) :
    liftCovG ν y s j l = liftCovG ν y s l j := by
  unfold liftCovG liftCov
  exact Finset.sum_congr rfl fun i _ => by ring

theorem liftCovG_posSemidef {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (y : Rows n p) (s : ℝ) : (liftCovG ν y s).PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext j l
    simp only [conjTranspose_apply, star_trivial]
    exact liftCovG_symm ν y s l j
  · have h := liftCov_psd weights (liftA y id) (liftR y id s) x
    unfold qf at h
    have e : star x ⬝ᵥ (liftCovG ν y s *ᵥ x) =
        ∑ j, ∑ l, x j * x l * liftCov ν (liftA y id) (liftR y id s) j l := by
      simp only [dotProduct, mulVec, star_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      unfold liftCovG; ring
    rw [e]; exact h

/-- **Square factor of the lift covariance.** -/
theorem lift_factor_exists {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (y : Rows n p) (s : ℝ) :
    ∃ A' : Matrix (Fin p) (Fin p) ℝ, ∀ j l, ∑ m, A' j m * A' l m = liftCovG ν y s j l := by
  have hM := liftCovG_posSemidef weights y s
  refine ⟨hM.sqrt, fun j l => ?_⟩
  have hs := hM.sqrt_mul_self
  have hH := hM.posSemidef_sqrt.1
  have e : ∀ m, hM.sqrt l m = hM.sqrt m l := fun m => by
    have := congrFun (congrFun hH m) l
    simpa [conjTranspose_apply] using this
  calc ∑ m, hM.sqrt j m * hM.sqrt l m = ∑ m, hM.sqrt j m * hM.sqrt m l :=
        Finset.sum_congr rfl fun m _ => by rw [e m]
    _ = (hM.sqrt * hM.sqrt) j l := by rw [mul_apply]
    _ = liftCovG ν y s j l := by rw [hs]

end Section811
end OrdinaryWildThreeHalves
