import SelfNormalized.Section818ScatterMGProduct
import SelfNormalized.Section818ScatterMGPrice
import SelfNormalized.Section818ScatterMGSum
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

/-- Uniform tilted moment bound for the true multiplier sum and its
recomputed scatter. The power of t in the leading exponent is exactly
quadratic with coefficient one half. -/
theorem scatter_mgf (wt:weightClass ν B) (an:0≤A) (bn:0≤B) (ln:0≤L)
    (dp:1≤D) (sp:0<σ) (d:Vec n)
    (sq:(∑i,d i^2)≤A) (center:|(∑i,d i^2)-1|≤A/D) (cube:(∑i,|d i|^3)≤A/(√D)^3)
    (cap:∀i,|d i|≤A/√D) (price:((∑i,d i^2)-1)^2+D*(∑i,d i^4)≤σ^2)
    (ts:|t|≤L*√D) (rs:|r|≤L*(D+1/σ)):
    (∫w,exp (t*U d w + r*V d w) ∂sample ν n) ≤ exp (t^2/2+cost A B L):=by
  have h:=row_sizes an ln dp sp cap price ts rs
  refine (scatter_product wt bn d h).trans (exp_le_exp.mpr ?_)
  exact add_prices an bn ln dp sp (by positivity) (by positivity) center cube
    (scatter_cross dp an sp sq price) (scatter_fourth dp an cube cap) price ts rs

end OrdinaryWildThreeHalves.EvenFit.Scatter
