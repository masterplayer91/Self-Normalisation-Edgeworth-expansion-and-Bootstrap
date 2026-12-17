import SelfNormalized.Section838Local
import SelfNormalized.Section838Bill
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
def diffLayer (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ) (J:Finset (Fin p)):=
  let A:=fun i=>F (coreIndex J i)
  radialSlope A (fitDual P (coreIndex J) A) s

def diff (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ) (s:ℝ):=
  affinePartial (diffLayer P F s) (p+2)

def radCost (κ η:ℝ) := 100*(4*factor η*(1+1/κ))^2
theorem rad_nn (κ η:ℝ) : 0≤radCost κ η:=by unfold radCost; positivity
theorem rescale (κ η:ℝ) (p k:ℕ) (s t:ℝ) :
    100*((s-t)*radCap κ (height η p) k)^2 ≤
      radCost κ η * (√(logSize 1 p)*(t-s))^2 * weight^k:=by
  refine le_trans (b:=radCost κ η * (√(logSize 1 p)*(t-s))^2 * (1+(k:ℝ))^4)
    (by unfold radCap height radCost;exact le_of_eq (by ring)) ?_
  exact mul_le_mul_of_nonneg_left (pay_poly k 4 (by decide))
    (mul_nonneg (rad_nn _ _) (sq_nonneg _))

def both (F:Matrix (Fin p) (Fin p) ℝ) (s t:ℝ) (J:Finset (Fin p)):=
  3*padded F s J + gaussianAtoms F t J

theorem both_nn (F:Matrix (Fin p) (Fin p) ℝ) (s t:ℝ) (J:Finset (Fin p)):
    0≤both F s t J:=add_nonneg (mul_nonneg (by norm_num) (padded_nn _ _ _)) (atoms_pos _ _ _)

theorem both_joint (F:Matrix (Fin p) (Fin p) ℝ) (s t:ℝ) (J:Finset (Fin p)):
    joint (both F s t) J = 3*joint (padded F s) J + upperIntersection F J t:=by
  rw [←atoms_are_intersections]
  simp only [both,joint,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem layer_error [NeZero p] (h:Central P F M κ U η (height η p) s) (t:ℝ)
    (J:Finset (Fin p)):
    |upperIntersection F J t-upperIntersection F J s-diffLayer P F s J*(t-s)| ≤
    radCost κ η * (√(logSize 1 p)*(t-s))^2 * cover (both F s t) weight J:=by
  let A:=fun i=>F (coreIndex J i)
  let V:=fitDual P (coreIndex J) A
  have w:=window h.law h.kp h.up h.fac h.hq h.sq h.lg J
  obtain ⟨hd,bb,eb,he⟩:=envelope h J
  have a:=local_error w.hp w.hm (s-t) he h.hq bb eb
  have r:=radial A V hd s t
  change |(∫z in shellEvent A s,likelihoodAt (dualSum V) (s-t) z ∂fitStd p) -
      ((fitStd p).real (shellEvent A s) + (s-t)*(∫z in shellEvent A s,fitLinear (dualSum V) z ∂fitStd p))| ≤
    100*((s-t)*radCap κ (height η p) J.card)^2*(3*joint (padded F s) J+
      (∫z in shellEvent A s,likelihoodAt (dualSum V) (s-t) z ∂fitStd p)) at a
  have e (u:ℝ) : (fitStd p).real (shellEvent A u)=upperIntersection F J u:=
    base_mass h.law h.kp h.up h.fac J u
  rw [←r,e,e,←both_joint] at a
  have eq:diffLayer P F s J = -(∫z in shellEvent A s,fitLinear (dualSum V) z ∂fitStd p):=rfl
  rw [eq,show ∀x y z:ℝ,x-y- -z*(t-s) = x-(y+(s-t)*z) from fun _ _ _=>by ring]
  unfold cover
  rw [←mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_right (rescale κ η p J.card s t) (joint_nn (both_nn _ _ _) _))
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
