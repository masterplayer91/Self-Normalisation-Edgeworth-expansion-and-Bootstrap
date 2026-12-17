import SelfNormalized.Section825RunLayer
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

variable (b v:Fin n→ℂ) (S:Finset (Fin n))

def partialPath (t:ℝ):ℂ:=
  layer b v S 0 t + (1-(t:ℂ))*layer b v S 1 t +
  (1-(t:ℂ))^2 * layer b v S 2 t + (1-(t:ℂ))^3 * layer b v S 3 t

theorem partial_deriv (t:ℝ):
    HasDerivAt (partialPath b v S) (4*(1-(t:ℂ))^3 * layer b v S 4 t) t:=by
  have h:HasDerivAt (fun x:ℝ=>1-(x:ℂ)) (-1) t:=by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_sub (1:ℂ)
  have d:=layer_deriv b v t S
  have h2:HasDerivAt (fun x:ℝ=>(1-(x:ℂ))^2) (-2*(1-(t:ℂ))) t:=by
    simp only [sq]
    convert h.mul h using 1
    ring
  have h3:HasDerivAt (fun x:ℝ=>(1-(x:ℂ))^3) (-3*(1-(t:ℂ))^2) t:=by
    convert h2.mul h using 1
    ring
  unfold partialPath
  convert (((d 0).add (h.mul (d 1))).add (h2.mul (d 2))).add
    (h3.mul (d 3)) using 1
  <;> norm_num <;> ring

theorem integral_fourth_identity :
    layer b v S 0 1 - (∑ k∈Finset.range 4, layer b v S k 0) =
      ∫ t in (0:ℝ)..1, 4*(1-(t:ℂ))^3 * layer b v S 4 t := by
  have lc:Continuous (layer b v S 4):=continuous_iff_continuousAt.mpr
    (fun t=>(layer_deriv b v t S 4).continuousAt)
  have cc:Continuous (fun t:ℝ=>4*(1-(t:ℂ))^3 * layer b v S 4 t):=by fun_prop
  have z:=intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a:=(0:ℝ)) (b:=1) (f:=partialPath b v S) (f':=fun t=>4*(1-(t:ℂ))^3 * layer b v S 4 t)
    (fun t _=> partial_deriv b v S t) (cc.intervalIntegrable ..)
  rw [z]
  norm_num [partialPath,Finset.sum_range_succ]

#print axioms integral_fourth_identity
end SelfNormalized.TwoRunBounds
end
