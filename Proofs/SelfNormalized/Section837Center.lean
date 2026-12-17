import SelfNormalized.Section837Effective
open Real MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
set_option maxHeartbeats 3000000
variable {k n p : ℕ} {a b c d t r A B C D H M U V Y R Z L K κ α : ℝ}
open WildOrthantGeometry (bil)
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {J : Finset (Fin p)} {x y : Rows n p} {u : Fin k ↪ Fin p}
variable {ι : Type*} [Fintype ι] (w : Weights ι p)
variable {ν : ProbabilityMeasure ℝ} {l : ℝ} {ω : Fin p → ℝ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit (fitStd fitFactor fitDual)
open EvenFit.One (fullCDF gramResponse)
open EvenFit.One.Trilinear (cubicResponse centeredCDF)
open EvenFit.One.Refit
open WildOrthantGeometry (orthant)
variable {s β : ℝ}
open EvenFit (Table outer affinePartial affineLayer)
open EvenFit.One.Trilinear (Cubic cubicLayer tensor monomial)
open scoped BigOperators
open EvenFit.One (fullTerm)
open EvenFit.One.Trilinear (weightedLayer weightedBase weightedMoment base_rows)
open EvenFit (gramDiff pop)
open WildCountSupport.PopulationAssembly (standardArray)

theorem base_mass (law : dataClass P M κ K) (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j) (J : Finset (Fin p)) (s : ℝ) :
    (fitStd p).real (fitFactor (fun i => F (coreIndex J i)) ⁻¹' orthant (flatCut s)) =
      upperIntersection F J s := by
  let T : Matrix (Fin J.card) (Fin p) ℝ := fun i => F (ordered J i)
  have mass : upperIntersection F J s = massAt P J (fun _ => s) :=
    population_intersection_precision P law kp up F fac J s
  rw [mass]
  rw [← gaussian_at law kp fac J (fun _ => s),
    map_measureReal_apply (measurable_factor T) (WildOrthantGeometry.orthant_meas _)]
  rfl

theorem zero_layer (law : dataClass P M κ K) (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j)
    (x : Rows n p) (s : ℝ) :
    weightedLayer P F x 0 s = fun J => upperIntersection F J s := by
  funext J
  by_cases e : J=∅
  · rw [e,zero_joint]
    simp [weightedLayer]
  simp only [weightedLayer,if_neg e,weightedMoment,Pi.zero_apply,
    zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,sum_const_zero,add_zero]
  exact base_mass law kp up fac J s

def gramCorrection (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) (s : ℝ) :=
  (∑ i,gramResponse n P F s (outer (x i))) / n -
    gramResponse n P F s (pop id P)

theorem gram_correction :
    gramResponse n P F s (gramDiff P x) = gramCorrection P F x s := by
  have e : EvenFit.raw id x = (n:ℝ)⁻¹ • ∑ i,outer (x i) := by
    funext j k
    simp only [EvenFit.raw,id_eq,Pi.smul_apply,smul_eq_mul,sum_apply,outer]
    ring
  rw [gramDiff,e,map_sub,map_smul,map_sum,smul_eq_mul,gramCorrection]
  ring

def gCorrection (P : ProbabilityMeasure (Fin p → ℝ))
    (F : Matrix (Fin p) (Fin p) ℝ) (x : Rows n p) (s : ℝ) :=
  gramCorrection P F x s + ∑ i,cubicResponse P F x s i

theorem full_center (law : dataClass P M κ K) (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j,(∑ a,F i a*F j a)=correl P i j)
    (x : Rows n p) (s : ℝ) :
    fullCDF P F x s = affinePartial (fun J => upperIntersection F J s)
      (truncOrder (rate n p)) + gCorrection P F x s := by
  have e := base_rows P F x 0 s
  simp only [weightedBase,zero_layer law kp up fac,Pi.zero_apply,
    zero_pow (by decide : (3:ℕ) ≠ 0),zero_sub,mul_neg,mul_one,sum_neg_distrib] at e
  rw [EvenFit.One.full_split,gram_correction,gCorrection]
  linarith only [e]

#print axioms full_center
end OrdinaryWildThreeHalves.Calibration.Endpoints
