import SelfNormalized.Section829MarkDerivative
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


/-- Transferring the compensated integral from the moment profile to the
exact fitted correction only costs a sixth-width weighted slope. -/
theorem replace_mark {f h:Rows n p→ℝ} {C:ℝ}
    (cn:0≤C) (approx:∀x,|h x-globalMark w χ d₀ a x|≤C*sixthWidth x)
    (dn:∀x,0≤trialDerivative w χ d₀ a x)
    (dm:Measurable (trialDerivative w χ d₀ a))
    (hm:Measurable h) (gm:Measurable (globalMark w χ d₀ a))
    (wi:Integrable (fun x=>sixthWidth x*trialDerivative w χ d₀ a x) (sample P n))
    (wb:(∫x,sixthWidth x*trialDerivative w χ d₀ a x ∂sample P n)≤B)
    (fi:Integrable (fun x=>f x-faceTrial w χ d₀ a x+h x*trialDerivative w χ d₀ a x)
          (sample P n))
    (fb:|∫x,f x-faceTrial w χ d₀ a x+h x*trialDerivative w χ d₀ a x ∂sample P n|≤J):
    Integrable (profileCost w χ d₀ a f) (sample P n) ∧
    |∫x,profileCost w χ d₀ a f x ∂sample P n|≤J+C*B:=by
  let v:=fun x=>f x-faceTrial w χ d₀ a x+h x*trialDerivative w χ d₀ a x
  let e:=fun x=>(h x-globalMark w χ d₀ a x)*trialDerivative w χ d₀ a x
  have bound(x:Rows n p):‖e x‖≤C*(sixthWidth x*trialDerivative w χ d₀ a x):=by
    unfold e
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (dn x),←mul_assoc]
    exact mul_le_mul_of_nonneg_right (approx x) (dn x)
  have ei:Integrable e (sample P n):=
    (wi.const_mul C).mono' ((hm.sub gm).mul dm).aestronglyMeasurable (ae_of_all _ bound)
  have eb:|∫x,e x ∂sample P n|≤C*B:=by
    rw [←Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono ei.norm (wi.const_mul C) bound).trans ?_)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left wb cn
  have id:profileCost w χ d₀ a f=fun x=>v x-e x:=by
    funext x
    unfold profileCost v e
    ring
  rw [id]
  refine ⟨fi.sub ei,?_⟩
  rw [integral_sub fi ei]
  exact (abs_sub ..).trans (add_le_add fb eb)

#print axioms replace_mark
end SelfNormalized.TwoRunBounds.Pop
end
