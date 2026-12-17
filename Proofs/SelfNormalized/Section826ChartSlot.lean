import SelfNormalized.Section826ChartPerturb
import SelfNormalized.Section826NoiseCutoff
import SelfNormalized.Section826ChartAffine
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.CubeDensityChart
open SelfNormalized.EmpiricalGaussian (spectrum normalize_matrix standardized)
open SelfNormalized.EmpiricalCube (radiusCDF factorRadius gaussian_cube_level radiusCDF_lip)
open scoped Topology ContDiff
variable {R S:Entries p} {κ U η D b ε:ℝ}

def slotMap (p:ℕ):ScatterSpace p→L[ℝ] Entries p×ℝ:=
  LinearMap.toContinuousLinearMap
    { toFun:=fun t=>(fun i j=>t (quadraticSlot i j),0)
      map_add':=by intro x y;ext <;>simp
      map_smul':=by intro r x;ext <;>simp }

theorem slot_norm (p:ℕ):‖slotMap p‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro t
  rw [one_mul,Prod.norm_def]
  refine max_le ?_ ?_
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i;apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun j=>norm_le_pi_norm t (quadraticSlot i j)
  change ‖(0:ℝ)‖≤_
  rw [norm_zero];exact norm_nonneg _

def chartWidth (x:Rows n p) (b:ℝ) (t:ScatterSpace p) (i:degreeSlots p 1):ℝ:=
  widthChart ((linearEquiv p).symm i) ((scatterEntry (normalizedRows x),b)+slotMap p t)

theorem slot_near {x:Rows n p} (near:‖scatterEntry (normalizedRows x)-R‖≤D)
    {t:ScatterSpace p} (ht:‖t‖≤3*D) (b:ℝ):
    let u:=(scatterEntry (normalizedRows x),b)+slotMap p t
    (∀i j,u.1 i j=u.1 j i) ∧ ‖u.1-R‖≤4*D:=by
  intro u
  constructor
  · intro i j
    change (∑l,normalizedRows x l i*normalizedRows x l j)+t (quadraticSlot i j)=
      (∑l,normalizedRows x l j*normalizedRows x l i)+t (quadraticSlot j i)
    rw [quadraticSlot_symm i j]
    simp only [mul_comm]
  have sn:‖(slotMap p t).1‖≤‖t‖:=
    (norm_fst_le _).trans (((slotMap p).le_opNorm t).trans
      (mul_le_of_le_one_left (norm_nonneg t) (slot_norm p)))
  change ‖scatterEntry (normalizedRows x)+(slotMap p t).1-R‖≤4*D
  rw [add_sub_right_comm]
  exact (norm_add_le ..).trans (by linarith)

#print axioms slot_near

end SelfNormalized.TwoRunBounds
end
