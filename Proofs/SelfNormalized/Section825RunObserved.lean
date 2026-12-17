import SelfNormalized.Section825RunMean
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

open SelfNormalized.Specification (momentBound)

/-- The observable numerator and the centered scatter coordinates in the
two raw-row experiments. The normalization of the two slots differs. -/
def observedPlane (x:Rows n p) (w:Fin n→ℝ):RankPlane p:=
  (fun j=>(∑i,rawFeature p 4 j (x i)*w i)/√(n:ℝ),
   fun j=>(∑i,rawFeature p 4 j (x i)*(w i^2-1))/(n:ℝ))

def planePair (z y:RankPlane p):ℝ:=(∑j,z.1 j*y.1 j)+∑j,z.2 j*y.2 j

def runCF (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p):ℂ:=
  planeTransform ν 1 (rawFeature p 4) x ∅ (degreeSlots p 1) (degreeSlots p 2) (scaled _ _ n z)

def runApprox (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p):ℂ:=
  ∑k∈Finset.range 4,planeLayer ν (rawFeature p 4) x (degreeSlots p 1)
    (degreeSlots p 2) (scaled _ _ n z) k 0

def runWeights (ν:ProbabilityMeasure ℝ) (n:ℕ):Measure (Fin n→ℝ):=
  Measure.pi (fun _:Fin n=>(ν:Measure ℝ))

instance instRunWeights (ν:ProbabilityMeasure ℝ) (n:ℕ):IsProbabilityMeasure (runWeights ν n):=
  Measure.pi.instIsProbabilityMeasure _

theorem plane_sums (x:Rows n p) (w:Fin n→ℝ) (z:RankPlane p):
    planePair z (observedPlane x w)=
    ∑i,quadPhase ((∑j,z.1 j*rawFeature p 4 j (x i))/√(n:ℝ))
      ((∑j,z.2 j*rawFeature p 4 j (x i))/(n:ℝ)) (w i):=by
  simp only [planePair,observedPlane,quadPhase,Finset.sum_add_distrib]
  congr 1
  · simp_rw [←mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul,←mul_assoc,
      ←Finset.sum_div]
    rw [Finset.sum_comm]
  simp_rw [←mul_div_assoc,div_mul_eq_mul_div,Finset.mul_sum,Finset.sum_mul,←mul_assoc,
    ←Finset.sum_div]
  rw [Finset.sum_comm]

theorem actual_cf (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p):
    phi (runWeights ν n) (fun w=>planePair z (observedPlane x w))=runCF ν x z:=by
  have h:(1:ℝ)∈Icc (0:ℝ) 1:=⟨zero_le_one,le_rfl⟩
  simp_rw [plane_sums]
  unfold runWeights runCF
  rw [independent_phases _ (fun i=>quadPhase ((∑j,z.1 j*rawFeature p 4 j (x i))/√(n:ℝ))
      ((∑j,z.2 j*rawFeature p 4 j (x i))/(n:ℝ))),plane_restrict ν h,Finset.sdiff_empty]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [lone_factor ν h,path_phi ν h]
  have e:(∑j,(z.2 j/√(n:ℝ))*rawFeature p 4 j (x i))/√(n:ℝ)=
      (∑j,z.2 j*rawFeature p 4 j (x i))/(n:ℝ):=by
    simp_rw [div_mul_eq_mul_div,←Finset.sum_div]
    rw [div_div,Real.mul_self_sqrt (Nat.cast_nonneg n)]
  simp only [scaled,e,sub_self,Complex.ofReal_one,Complex.ofReal_zero,one_mul,zero_mul,add_zero]

#print axioms actual_cf

end SelfNormalized.TwoRunBounds
end
