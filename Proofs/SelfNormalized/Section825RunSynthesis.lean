import SelfNormalized.Section825RunObserved
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap)
set_option maxHeartbeats 1200000
variable {n p d : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u α δ a : ℝ} {Ω : Type*}

open SelfNormalized.Specification (momentBound)

def synthesis (μ:Measure (RankPlane p)) (g:RankPlane p→ℂ) (y:RankPlane p):ℂ:=
  ∫z,g z*Complex.exp ((planePair z y:ℂ)*Complex.I) ∂μ

variable {μ:Measure (RankPlane p)} {g:RankPlane p→ℂ} {m:ℕ} {U:ℝ}

theorem weight_int (wt:spectralWeight μ a m n U g):Integrable g μ:=by
  refine wt.2.1.mono' wt.1.aestronglyMeasurable ?_
  exact ae_of_all _ fun z=>le_mul_of_one_le_right (norm_nonneg _)
    (one_le_pow₀ (freqAmp_ge z))

theorem synthesis_fubini [SigmaFinite μ] (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    (wt:spectralWeight μ a m n U g):
    Integrable (fun w=>synthesis μ g (observedPlane x w)) (runWeights ν n) ∧
    (∫w,synthesis μ g (observedPlane x w) ∂runWeights ν n) =
      ∫z,g z*runCF ν x z ∂μ:=by
  let F:=fun w z=>g z*Complex.exp ((planePair z (observedPlane x w):ℂ)*Complex.I)
  have mm:Measurable (Function.uncurry F):=by
    unfold Function.uncurry F
    refine (wt.1.comp measurable_snd).mul ?_
    unfold planePair observedPlane
    fun_prop
  have i:Integrable (Function.uncurry F) ((runWeights ν n).prod μ):=by
    have j:Integrable (fun u:(Fin n→ℝ)×RankPlane p=>‖g u.2‖) ((runWeights ν n).prod μ):=by
      simpa only [one_mul] using
        (integrable_const (μ:=runWeights ν n) (1:ℝ)).mul_prod (weight_int wt).norm
    refine j.mono' mm.aestronglyMeasurable ?_
    filter_upwards with u
    simp [Function.uncurry,F,norm_mul,Complex.norm_exp_ofReal_mul_I]
  refine ⟨i.integral_prod_left, (integral_integral_swap i).trans ?_⟩
  apply integral_congr_ae
  filter_upwards with z
  rw [←actual_cf]
  unfold F phi
  rw [integral_const_mul]

theorem actual_error [SigmaFinite μ] (ν:ProbabilityMeasure ℝ) (x:Rows n p)
    (wt:spectralWeight μ a m n U g) (i:Integrable (fun z=>g z*thirdError ν x z) μ):
    Integrable (fun z=>g z*runApprox ν x z) μ ∧
    ‖(∫w,synthesis μ g (observedPlane x w) ∂runWeights ν n)-
      (∫z,g z*runApprox ν x z ∂μ)‖ ≤ ∫z,‖g z*thirdError ν x z‖ ∂μ:=by
  have h:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  have f:Continuous (runCF ν x):=(plane_continuous_transform ν h (rawFeature p 4) x ∅
    (degreeSlots p 1) (degreeSlots p 2)).comp (scaled_continuous _ _ _)
  have j:Integrable (fun z=>g z*runCF ν x z) μ:=by
    refine (weight_int wt).norm.mono' (wt.1.mul f.measurable).aestronglyMeasurable ?_
    filter_upwards with z
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (plane_norm ν h (rawFeature p 4) x ∅ _ _ _)
  have e: (fun z=>g z*runApprox ν x z)=(fun z=>g z*runCF ν x z-g z*thirdError ν x z):=by
    funext z
    rw [show thirdError ν x z=runCF ν x z-runApprox ν x z by rfl]
    ring
  rw [e,(synthesis_fubini ν x wt).2,integral_sub j i,sub_sub_cancel]
  exact ⟨j.sub i,norm_integral_le_integral_norm _⟩

#print axioms actual_error

end SelfNormalized.TwoRunBounds
end
