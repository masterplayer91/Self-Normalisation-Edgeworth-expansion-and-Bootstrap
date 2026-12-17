import SelfNormalized.Section827JetPlane
import SelfNormalized.Section827JetSubset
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

def normalRest (x:Rows n p) (z:RankPlane p) (D:Finset (Fin n)):ℂ:=
  ∏i∈Finset.univ \ D,gaussArm x z i

def evenLayer (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p) (k:ℕ):ℂ:=
  ∑D∈(Finset.univ:Finset (Fin n)).powersetCard k,
    mixPair (deltaArm ν x z) (deltaArm ν x (flipNum z)) D * normalRest x z D

def polynomialLayer (r:ℝ) (x:Rows n p) (z:RankPlane p) (k:ℕ):ℂ:=
  ∑D∈(Finset.univ:Finset (Fin n)).powersetCard k,
    baseCorrection (jetCubic x z) (jetQuartic r x z) k D * gaussCF x z

def evenPolynomial (r:ℝ) (x:Rows n p) (z:RankPlane p):ℂ:=
  gaussCF x z + polynomialLayer r x z 1 + polynomialLayer r x z 2

def evenTransform (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p):ℂ:=
  (runApprox ν x z+runApprox ν x (flipNum z))/2

theorem even_transform_layers (ν:ProbabilityMeasure ℝ) (x:Rows n p) (z:RankPlane p):
    evenTransform ν x z= gaussCF x z + evenLayer ν x z 1 + evenLayer ν x z 2 +
      evenLayer ν x z 3:=by
  have h : evenTransform ν x z=∑k∈Finset.range 4,evenLayer ν x z k:=by
    rw [evenTransform,runApprox,runApprox,←Finset.sum_add_distrib,Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [planeLayer,planeLayer,←Finset.sum_add_distrib,Finset.sum_div,evenLayer]
    refine Finset.sum_congr rfl ?_
    intro D _
    rw [gauss_unmarked,gauss_unmarked,delta_set,delta_set]
    simp only [gaussArm_flip,mixPair,normalRest]
    ring
  have ez:evenLayer ν x z 0=gaussCF x z:=by
    simp [evenLayer,gaussCF,normalRest,mixPair,show (1:ℂ)+1=2 by norm_num]
  rw [h]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,ez]

theorem marked_normal (x:Rows n p) (z:RankPlane p) (r:ℝ) (k:ℕ) (D:Finset (Fin n)):
    baseCorrection (fun i=>jetCubic x z i*gaussArm x z i)
      (fun i=>jetQuartic r x z i*gaussArm x z i) k D * normalRest x z D=
      baseCorrection (jetCubic x z) (jetQuartic r x z) k D * gaussCF x z:=by
  have e:(∏i∈D,gaussArm x z i)*normalRest x z D=gaussCF x z:=
    by rw [mul_comm];exact Finset.prod_sdiff (Finset.subset_univ _)
  unfold baseCorrection
  simp only [Finset.prod_mul_distrib]
  split_ifs <;>simp only [mul_assoc,e,zero_mul]

theorem normalRest_decay {x:Rows n p} (damp:PathDamping (rawFeature p 4) a x)
    (ap:0<a) (D:Finset (Fin n)) (hd:D.card≤4) (z:RankPlane p):
    ‖normalRest x z D‖ ≤ exp (-a*min (n:ℝ) (firstEnergy z)):=by
  unfold normalRest
  rw [←gauss_unmarked runOneLaw,planeTransform_eq]
  refine (damp runOneLaw (.inl rfl) 0 ⟨le_rfl,zero_le_one⟩ D hd _ _).trans
    (Real.exp_le_exp.mpr ?_)
  refine mul_le_mul_of_nonpos_left (min_le_min le_rfl ?_) (by linarith)
  rw [plane_energy]
  unfold planeEnergy
  exact le_add_of_nonneg_right (by split <;> positivity)

#print axioms even_transform_layers
#print axioms marked_normal

end SelfNormalized.TwoRunBounds
end
