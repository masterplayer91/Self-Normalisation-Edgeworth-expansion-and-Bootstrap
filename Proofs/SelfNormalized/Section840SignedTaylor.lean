import SelfNormalized.Section840CoreBase
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion
open Calibration.Endpoints.Strip (projectedGap)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 5500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {J:Fin k ↪ Fin p} {s H T B c V W ε a:ℝ} {θ:Vec k}
variable {K E v S:ℝ}


theorem taylor_cap (z d f:ℂ) (bound:‖f‖≤exp c)
    (mode:f=Complex.exp (z-d) ∨ f=0) :
    ‖f-(1+z+core z d+One.skew z d)‖≤
      2*cost c*(radius z d^4+(if f=0 then 1 else 0)):=by
  have h:=cost_big c
  have cn:=cost_nn c
  have rn:=rnon z d
  have e:‖1+z+core z d+One.skew z d‖≤
      1+radius z d+radius z d^2+2*radius z d^3:=by
    refine (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans ?_) (core_le ..))) (One.skew_le ..))
    rw [norm_one];exact add_le_add le_rfl (le_add_of_nonneg_right (sqrt_nonneg _))
  rcases le_total (radius z d) 1 with sm|big
  · rcases mode with rfl|rfl
    · rw [if_neg (Complex.exp_ne_zero _),add_zero]
      exact (One.cubic_small sm).trans (mul_le_mul_of_nonneg_right
        (by linarith only [h.1,h.2.1]) (by positivity))
    · rw [zero_sub,norm_neg,if_pos rfl]
      refine e.trans ?_
      linarith only [sm,pow_le_one₀ rn sm (n:=2),pow_le_one₀ rn sm (n:=3),
        mul_nonneg cn (pow_nonneg rn 4),h.1]
  · refine (norm_sub_le ..).trans ((add_le_add bound e).trans ?_)
    have ez:0≤(if f=0 then (1:ℝ) else 0):=by split<;>norm_num
    linarith only [mul_nonneg cn ez, one_le_pow₀ big (n:=4),
      le_mul_of_one_le_right (exp_nonneg c) (one_le_pow₀ big (n:=4)),
      mul_le_mul_of_nonneg_right h.2.2.1 (pow_nonneg rn 4),
      mul_le_mul_of_nonneg_right h.1 (pow_nonneg rn 4),
      pow_le_pow_right₀ big (by decide:2≤4),pow_le_pow_right₀ big (by decide:3≤4),
      le_self_pow₀ big (by decide:4≠0)]
#print axioms taylor_cap
end OrdinaryWildThreeHalves.EvenFit.Signed
