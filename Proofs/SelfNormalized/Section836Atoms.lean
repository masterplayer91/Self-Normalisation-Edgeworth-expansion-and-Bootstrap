import SelfNormalized.Section835Transfer
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open ProbabilityTheory
open WildCountSupport.Specification (correl)
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation gaussianWeight violations)
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {c z : ℝ}

def gaussianAtoms (F : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :=
  gaussianWeight F (fun _ => Set.Iic t)

theorem atoms_pos (F : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (J : Finset (Fin p)) :
    0 ≤ gaussianAtoms F t J := measureReal_nonneg

theorem atoms_are_intersections (F : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) (J : Finset (Fin p)) :
    joint (gaussianAtoms F t) J = upperIntersection F J t := by
  let X := correlatedObservation F
  let I := fun _ : Fin p => Set.Iic t
  let N := fun g => violations I (X g)
  have xm : Measurable X := by unfold X correlatedObservation;fun_prop
  have m (T) : MeasurableSet (N ⁻¹' {T}) :=
    (WildCountSupport.PopulationAssembly.measurable_pattern I (fun _=>measurableSet_Iic) T).preimage xm
  let μ := standardArray p
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  change joint (patterns μ N) J = μ.real (exceed X J t)
  rw [patterns_joint μ N m]
  congr 1
  ext g
  simp only [exceed,Set.mem_setOf_eq,Finset.subset_iff,N,violations,
    WildCountSupport.ProjectionSummation.exitPattern,I,mem_filter,mem_univ,
    true_and,Set.mem_compl_iff,Set.mem_Iic,not_le]

theorem gaussian_avoid (F : Matrix (Fin p) (Fin p) ℝ) (t : ℝ) :
    avoid (gaussianAtoms F t) univ = gaussianMaxCDF F t := by
  let X := correlatedObservation F
  let I := fun _ : Fin p => Set.Iic t
  let N := fun g => violations I (X g)
  have xm : Measurable X := by unfold X correlatedObservation;fun_prop
  have m (T) : MeasurableSet (N ⁻¹' {T}) :=
    (WildCountSupport.PopulationAssembly.measurable_pattern I (fun _=>measurableSet_Iic) T).preimage xm
  let μ := standardArray p
  letI : IsProbabilityMeasure μ := Measure.pi.instIsProbabilityMeasure _
  change avoid (patterns μ N) univ = μ.real {g | ∀ j,X g j ≤ t}
  rw [patterns_avoid μ N m]
  congr 1
  ext g
  simp [N,violations,I,WildCountSupport.ProjectionSummation.exitPattern,filter_eq_empty_iff]

theorem atom_face (law : dataClass P M κ K)
    (fac : ∀ i j, (∑ l,F i l*F j l)=correl P i j) (t : ℝ) (j : Fin p) :
    joint (gaussianAtoms F t) {j} = normalTail t := by
  rw [atoms_are_intersections]
  let X := correlatedObservation F
  let μ := standardArray p
  have xm : Measurable X := by unfold X correlatedObservation;fun_prop
  have diag (i) : (F*F.transpose) i i=1 := by
    simpa only [Matrix.mul_apply,Matrix.transpose_apply] using
      (fac i i).trans ((gaussian_class_from_data P law).1 i).2
  have marg : μ.map (fun g => X g j)=gaussianReal 0 1 := by
    have m := WildCountSupport.ProjectedSandwich.factorLaw_marginal F diag j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply j)
      (show Measurable F.mulVec by unfold Matrix.mulVec dotProduct;fun_prop)] at m
    exact m
  have h : exceed X {j} t=(fun g => X g j) ⁻¹' Set.Ioi t := by ext g;simp [exceed]
  change μ.real (exceed X {j} t)=(gaussianReal 0 1).real (Set.Ioi t)
  rw [h,←marg,map_measureReal_apply
    (show Measurable (fun g=>X g j) from (measurable_pi_apply j).comp xm) measurableSet_Ioi]

#print axioms atom_face
end OrdinaryWildThreeHalves.Calibration.Endpoints
