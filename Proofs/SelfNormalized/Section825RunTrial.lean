import SelfNormalized.Section825RunSynthesis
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

variable [NeZero p] {b ρ M U:ℝ}

/-- A common bound on the conditional expectations of observable tests,
with the weights allowed to depend on the observed data. -/
theorem observable_mean (P:RowLaw p) (gap:liftGap P 4 b ρ) (bp:0<b) (ru:ρ<1)
    (mom:momentBound P 3 M) :
    ∃ a:ℝ, 0<a ∧ ∀ (U:ℝ), 0<U → ∀ m:ℕ, ∃ C:ℝ, 0<C ∧
    ∀ n:ℕ, ∀ [NeZero n],
      let Q:=Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
      ∃ L:Rows n p→ℝ, Measurable L ∧ Integrable L Q ∧
        (∫ x,L x ∂Q) ≤ C/(n:ℝ)^2 ∧
        ∀ (x:Rows n p) (ν:ProbabilityMeasure ℝ), ν=runOneLaw ∨ ν=runTwoLaw →
          ∀(μ:Measure (RankPlane p)) [SigmaFinite μ] (g:RankPlane p→ℂ),
          spectralWeight μ a m n U g →
          ‖(∫w,synthesis μ g (observedPlane x w) ∂runWeights ν n)-
            (∫z,g z*runApprox ν x z ∂μ)‖ ≤ L x:=by
  obtain ⟨a,ap,h⟩:=third_order_mean P gap bp ru mom
  refine ⟨a,ap,?_⟩
  intro U up m
  obtain ⟨C,cp,k⟩:=h U up m
  refine ⟨C,cp,?_⟩
  intro n _ Q
  obtain ⟨L,lm,li,r,f⟩:=k n
  refine ⟨L,lm,li,r,?_⟩
  intro x ν law μ _ g wt
  obtain ⟨i,e⟩:=f x ν law μ g wt
  exact (actual_error ν x wt i).2.trans e

/-- Real part of a conditional Fourier prediction. -/
def prediction (μ:Measure (RankPlane p)) (g:RankPlane p→ℂ)
    (ν:ProbabilityMeasure ℝ) (x:Rows n p):=
  (∫z,g z*runApprox ν x z ∂μ).re

def trial (μ:Measure (RankPlane p)) (g:RankPlane p→ℂ) (x:Rows n p) (w:Fin n→ℝ):=
  (synthesis μ g (observedPlane x w)).re

omit [NeZero p] in
theorem conditional_trial {x:Rows n p} {m:ℕ} {C:ℝ}
    (t:thirdRegular a C U m x) (law:ν=runOneLaw ∨ ν=runTwoLaw)
    {μ:Measure (RankPlane p)} [SigmaFinite μ] {g:RankPlane p→ℂ}
    (wt:spectralWeight μ a m n U g):
    Integrable (trial μ g x) (runWeights ν n) ∧
    |(∫w,trial μ g x w ∂runWeights ν n)-prediction μ g ν x| ≤ C*sixthWidth x:=by
  obtain ⟨i,e⟩:=t ν law μ g wt
  have k:=(actual_error ν x wt i).2.trans e
  have j:=(synthesis_fubini ν x wt).1
  refine ⟨j.re,?_⟩
  unfold trial prediction
  have h:(∫w,(synthesis μ g (observedPlane x w)).re ∂runWeights ν n)=
      (∫w,synthesis μ g (observedPlane x w) ∂runWeights ν n).re:=integral_re j
  rw [h,←Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans k

#print axioms observable_mean
#print axioms conditional_trial

end SelfNormalized.TwoRunBounds
end
