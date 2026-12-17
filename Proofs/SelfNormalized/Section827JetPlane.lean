import SelfNormalized.Section827JetSymbols
import SelfNormalized.Section827SymmetryBase
import SelfNormalized.Section825RunObserved
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap momentBound)
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u a b K H M U C L ρ η κ : ℝ}

def phaseS (x:Rows n p) (z:RankPlane p) (i:Fin n):ℝ:=
  (∑ j,z.1 j*rawFeature p 4 j (x i))/√(n:ℝ)
def phaseT (x:Rows n p) (z:RankPlane p) (i:Fin n):ℝ:=
  (∑ j,z.2 j*rawFeature p 4 j (x i))/(n:ℝ)
def gaussArm (x:Rows n p) (z:RankPlane p) (i:Fin n):ℂ:=rowNormal (phaseS x z i)
def gaussCF (x:Rows n p) (z:RankPlane p):ℂ:=∏i,gaussArm x z i
def deltaArm (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p) (i:Fin n):ℂ:=
  rowDiff ν (phaseS x z i) (phaseT x z i)
def jetCubic (x:Rows n p) (z:RankPlane p) (i:Fin n):ℂ:=
  oddSymbol (phaseS x z i) (phaseT x z i)
def jetQuartic (r:ℝ) (x:Rows n p) (z:RankPlane p) (i:Fin n):ℂ:=
  evenSymbol r (phaseS x z i) (phaseT x z i)

@[simp] theorem phaseS_flip (x:Rows n p) (z:RankPlane p) (i:Fin n):
    phaseS x (flipNum z) i= -phaseS x z i:=by
  simp only [phaseS,flipNum,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,neg_div]
@[simp] theorem phaseT_flip (x:Rows n p) (z:RankPlane p) (i:Fin n):
    phaseT x (flipNum z) i=phaseT x z i:=rfl
@[simp] theorem gaussArm_flip (x:Rows n p) (z:RankPlane p) (i:Fin n):
    gaussArm x (flipNum z) i=gaussArm x z i:=by simp only [gaussArm,phaseS_flip,rowNormal,neg_sq]

theorem gauss_unmarked (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p)
    (D:Finset (Fin n)):
    planeTransform ν 0 (rawFeature p 4) x D (degreeSlots p 1) (degreeSlots p 2)
      (scaled _ _ n z)=∏i∈Finset.univ \ D,gaussArm x z i:=by
  have h:(0:ℝ)∈Icc (0:ℝ) 1:=⟨le_rfl,zero_le_one⟩
  rw [plane_restrict ν h]
  apply Finset.prod_congr rfl
  intro i _
  rw [lone_factor ν h,path_phi ν h]
  simp only [Complex.ofReal_zero,zero_mul,zero_add,sub_zero,Complex.ofReal_one,one_mul]
  rfl

theorem delta_set (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p)
    (D:Finset (Fin n)):
    pathDifferences ν (rawFeature p 4) x (degreeSlots p 1) (degreeSlots p 2) D
      (scaled _ _ n z)=∏i∈D,deltaArm ν x z i:=by
  apply Finset.prod_congr rfl
  intro i _
  exact scaled_difference ν _ x i _ _ z

theorem gaussCF_cont (x:Rows n p):Continuous (gaussCF x):=by
  unfold gaussCF gaussArm rowNormal phaseS
  fun_prop

#print axioms gauss_unmarked

end SelfNormalized.TwoRunBounds
end
