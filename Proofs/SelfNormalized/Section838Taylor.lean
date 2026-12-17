import SelfNormalized.Section838Layers
open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildOrthantGeometry (orthant)
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k n p m : ℕ} {B M κ U c t s z L b q a D K r H η : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)}
open WildCountSupport.PopulationAssembly (standardArray)
def jointBudget (κ U η c:ℝ):=radCost κ η*(3*amount U η+genBudget U η c weight)
theorem jnn (κ U η c:ℝ) : 0≤jointBudget κ U η c:=
  mul_nonneg (rad_nn _ _) (by unfold amount genBudget;positivity)
theorem gen_mono (F:Matrix (Fin p) (Fin p) ℝ) (st:s≤t):
    generating (gaussianAtoms F t) weight ≤ generating (gaussianAtoms F s) weight:=by
  letI : IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  rw [←cover_sum,←cover_sum]
  apply sum_le_sum
  intro J _
  unfold cover
  rw [atoms_are_intersections,atoms_are_intersections]
  exact mul_le_mul_of_nonneg_left (measureReal_mono (μ:=standardArray p)
    (fun _ h i hi=>lt_of_le_of_lt st (h i hi))) (pow_nonneg wpos _)
variable [NeZero p] (h:Central P F M κ U η (height η p) s)
include h
theorem Central.both_budget (cn:0≤c) (near:s-t≤c/√(logSize 1 p)):
    generating (both F s t) weight ≤ 3*amount U η+genBudget U η c weight:=by
  have a:=lower_count h.law h.fac h.up h.ep h.eu (le_refl 0) h.lower h.upper
    (show s-s≤0/√(logSize 1 p) by simp) le_rfl wpos
  have b:=padded_budget wpos a
  have u:s-min s t≤c/√(logSize 1 p):=by
    rcases le_total s t with a'|a'
    · rw [min_eq_left a',sub_self];positivity
    · rw [min_eq_right a'];exact near
  have g:=lower_count h.law h.fac h.up h.ep h.eu cn h.lower h.upper u (min_le_left _ _) wpos
  have e : generating (both F s t) weight =
      3*generating (padded F s) weight + generating (gaussianAtoms F t) weight:=by
    simp only [generating,both,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  rw [e]
  exact add_le_add (mul_le_mul_of_nonneg_left b (by norm_num))
    ((gen_mono F (min_le_right s t)).trans g)

theorem Central.taylor (cn:0≤c) (near:s-t≤c/√(logSize 1 p)):
    |gaussianMaxCDF F t-gaussianMaxCDF F s-diff P F s*(t-s)| ≤
      jointBudget κ U η c*(√(logSize 1 p)*(t-s))^2:=by
  have b:=h.both_budget cn near
  have n:=mul_nonneg (rad_nn κ η) (sq_nonneg (√(logSize 1 p)*(t-s)))
  have e:=partial_bound (p+2) (both_nn F s t) wpos n (layer_error h t)
  have eq:affinePartial (fun J=>upperIntersection F J t-upperIntersection F J s-
        diffLayer P F s J*(t-s)) (p+2) =
      gaussianMaxCDF F t-gaussianMaxCDF F s-diff P F s*(t-s):=by
    rw [complete_sum F t,complete_sum F s]
    simp only [diff,affinePartial,affineLayer,sum_sub_distrib,mul_sub,sum_mul,mul_assoc]
  rw [eq] at e
  exact (e.trans (mul_le_mul_of_nonneg_left b n)).trans_eq (by unfold jointBudget;ring)

#print axioms Central.taylor
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
