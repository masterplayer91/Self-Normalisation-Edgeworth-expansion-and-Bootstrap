import SixthRankBrackets
import SectionThreeCube
import FittedRawRankPrice
import EmpiricalSixthCube

open MeasureTheory Real Set
open scoped Matrix BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments EmpiricalCube ShiftedInversion OrdinaryCLT EmpiricalPrice EmpiricalReservoir
open EmpiricalTwoBands EmpiricalRankEvents EmpiricalMoments EmpiricalGaussian

theorem absolute_score_nonneg {n p:ℕ}[NeZero p](x:Rows n p):0≤maximum .absolute x:=by
  let j:Fin p:=Classical.arbitrary _
  exact (abs_nonneg (component x j)).trans ((maximum_le_iff .absolute x _).mp le_rfl j)

theorem radius_coordinate_strict {p:ℕ}[NeZero p](A:Matrix (Fin p) (Fin p) ℝ)(diag:∀j,(A*A.transpose) j j=1):
    StrictMonoOn (radiusCDF A) (Ici 0):=by
  have ca:Continuous A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  let j:Fin p:=Classical.arbitrary _
  have ne:0<‖A*ᵥA j‖:=by
    apply norm_pos_iff.mpr
    intro eq
    have e:((A*ᵥA j) j)=1:=diag j
    rw [eq] at e
    norm_num at e
  apply gaussian_radius_strict (fun z=>‖A*ᵥz‖) ca.norm _ ⟨A j,ne⟩
  intro q qp z
  simp [Matrix.mulVec_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg qp]

theorem radius_coordinate_order {n p:ℕ}[NeZero p](A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(A*A.transpose) j j=1)(x:Rows n p){η t:ℝ}(ep:0<η)(ap:0<t)(au:t≤1-η):
    (radiusCDF A (maximum .absolute x)≤t ↔ maximum .absolute x≤factorRadius A t) ∧
    (radiusCDF A (maximum .absolute x)<t ↔ maximum .absolute x<factorRadius A t):=by
  obtain ⟨_,qp,_,lv⟩:=gaussian_cube_level A diag ep ap au
  have mg:=radius_coordinate_strict A diag
  have xp:maximum .absolute x∈Ici 0:=absolute_score_nonneg x
  have rp:factorRadius A t∈Ici 0:=qp
  have el:=mg.le_iff_le xp rp;have et:=mg.lt_iff_lt xp rp
  rw [lv] at el et
  exact ⟨el,et⟩

theorem radius_boundary {p:ℕ}[NeZero p](A:Matrix (Fin p) (Fin p) ℝ)(t:ℝ):
    gaussianBoundary A (cube t) 0=radiusCDF A t:=by
  have mb:MeasurableSet (cube (p:=p) t):=by
    change MeasurableSet {x:Vec p|∀j,|x j|≤t}
    simp only [Set.setOf_forall];exact MeasurableSet.iInter (fun j=>measurableSet_le (measurable_pi_apply j).abs measurable_const)
  rw [←ProjectedSandwich.factorLaw_boundary A _ mb,ProjectedSandwich.factorLaw,map_measureReal_apply (by unfold Matrix.mulVec dotProduct;fun_prop) mb]
  congr 1;ext z
  exact (pi_norm_le_iff_of_nonempty (A*ᵥz)).symm

/-- The fitted CDF in Gaussian probability units is the probability of the
physical cube under the actual, standardized discrete empirical parent. -/
theorem physical_fitted_rank {n p:ℕ}[NeZero p][NeZero n](x:Rows n p)(A:Matrix (Fin p) (Fin p) ℝ)
    (diag:∀j,(A*A.transpose) j j=1)(pos:∀j,0 < inSample x j j){η t:ℝ}(ep:0<η)(ap:0<t)(au:t≤1-η):
    fittedCubeCDF x (radiusCDF A) t=rectangleMass (cubeParent x) n (cube (factorRadius A t)):=by
  let r:=factorRadius A t
  have cmp(i:Fin n→Fin n):radiusCDF A (maximum .absolute (selected x i))≤t ↔ maximum .absolute (selected x i)≤r:=
    (radius_coordinate_order A diag _ ep ap au).1
  have f:fittedCubeCDF x (radiusCDF A) t=empirical x {y|maximum .absolute y≤r}:=by
    simp [fittedCubeCDF,ecdf,empirical,cmp]
  let E:={y:Rows n p|maximum .absolute y≤r}
  have me:MeasurableSet E:=measurableSet_le (maximum_measurable _) measurable_const
  have mp:MeasurePreserving (fun z:Fin n→Fin n=>fun i=>cubeRows x (z i))
      (Measure.pi (fun _:Fin n=>indexLaw n)) (Measure.pi (fun _:Fin n=>(cubeParent x:Measure (Vec p)))):=
    measurePreserving_pi _ _ (f:=fun _:Fin n=>cubeRows x) (fun _=>⟨measurable_of_finite _,rfl⟩)
  rw [f,EmpiricalTube.fitted_exact x _ me,standardized_cube_labels x pos]
  change _=rectangleMass (cubeParent x) n (cube r)
  rw [show (Measure.pi (fun _:Fin n=>indexLaw n)).real {z|maximum .absolute (fun i=>cubeRows x (z i))≤r}=
      (Measure.pi (fun _:Fin n=>(cubeParent x:Measure (Vec p)))).real E from mp.measureReal_preimage me.nullMeasurableSet]
  congr 2;ext y
  exact maximum_le_iff .absolute y r

/-- The order-two section 2 cube coefficient, in Gaussian probability units,
using the law actually fitted at x, not its population counterpart. -/
def fittedRawSecond {n p:ℕ}[NeZero n](x:Rows n p)(t:ℝ):ℝ:=
  signedCoefficient (cubeParent x) (sampleFactor x) (cube (factorRadius (sampleFactor x) t)) 4 2/(n:ℝ)

theorem fitted_raw_signed_chart {n p:ℕ}[NeZero p][NeZero n](x:Rows n p){η ε:ℝ}
    (diag:∀j,(sampleFactor x*(sampleFactor x).transpose) j j=1)(pos:∀j,0 < inSample x j j)(ep:0<η)
    (raw:∀r:ℝ,|rectangleMass (cubeParent x) n (cube r)-(gaussianBoundary (sampleFactor x) (cube r) 0+
        signedCoefficient (cubeParent x) (sampleFactor x) (cube r) 4 2/(n:ℝ))|≤ε):
    ∀t∈Icc (η/2) (1-η/2),|fittedCubeCDF x (radiusCDF (sampleFactor x)) t-(t+fittedRawSecond x t)|≤ε:=by
  intro t ht
  have tp:0<t:=(half_pos ep).trans_le ht.1
  obtain ⟨_,_,_,eq⟩:=gaussian_cube_level (sampleFactor x) diag (half_pos ep) tp ht.2
  rw [physical_fitted_rank x _ diag pos (half_pos ep) tp ht.2]
  have h:=raw (factorRadius (sampleFactor x) t)
  rw [radius_boundary,eq] at h
  exact h

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.physical_fitted_rank
#print axioms SelfNormalized.EmpiricalPrepivot.fitted_raw_signed_chart
