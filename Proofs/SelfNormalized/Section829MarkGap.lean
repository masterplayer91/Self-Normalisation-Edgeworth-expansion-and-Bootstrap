import SelfNormalized.Section829MarkGapMean
import SelfNormalized.Section829MarkGapPrice

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level)
open SelfNormalized.CubeDensityChart
set_option maxHeartbeats 1500000
variable {n p m k i : ℕ} {b ρ c M a t u s U B L d r H T η V κ D F A J : ℝ} {P : RowLaw p}
variable [NeZero p] [NeZero n]
  {w:NumSpace p→ℂ} {K:NumSpace p→ℝ} {χ:ScatterSpace p→ℝ} {d₀:Rows n p}

variable {h:Rows n p→ℝ} {C:ℝ}


omit [NeZero p] in
theorem AtLevel.gaps (l:AtLevel w χ d₀ η L F a H h)
    (hm:momentBound P 6 M) (cp:0<C) (an:AnalysisBound P n 22 C)
    (q:KernelLaw n T w K) (tp:0<T) (rs:1/(n:ℝ)^2≤η/8) :
    (let e:=gapCharge w χ d₀ (moved a h) T (1/(n:ℝ)^2)
     Integrable e (sample P n) ∧ (∫x,e x ∂sample P n)≤gapFactor p L C T M*logWeight n*(1/(n:ℝ)^2)) ∧
    ∀r:ℝ, 1/(n:ℝ)^2≤r → r≤η/8 →
       let e:=fun x=>sixthWidth x*gapCharge w χ d₀ (moved a h) T r x
       Integrable e (sample P n) ∧
         (∫x,e x ∂sample P n)≤gapFactor p L C T M*logWeight n*(1/(n:ℝ)^2)*r:=by
  constructor
  · obtain ⟨i,b⟩:=l.gap_small_mean an q rs
    dsimp only [gapCharge]
    refine ⟨i.add (integrable_const _),?_⟩
    rw [integral_add i (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul]
    exact (add_le_add b le_rfl).trans (gap_small_cost tp)
  intro r hr re
  obtain ⟨i,b⟩:=l.gap_wide_mean an q hr re
  obtain ⟨wi,wb⟩:=sixthWidth_mean (n:=n) P M hm
  have ct:0≤2*T/(n:ℝ)^2:=by positivity
  simp only [gapCharge,mul_add (sixthWidth _)]
  refine ⟨i.add (wi.mul_const _),?_⟩
  rw [integral_add i (wi.mul_const _),integral_mul_const]
  exact (add_le_add b (mul_le_mul_of_nonneg_right wb ct)).trans (gap_wide_cost tp hr)

#print axioms AtLevel.gaps
end SelfNormalized.TwoRunBounds.Pop
end
