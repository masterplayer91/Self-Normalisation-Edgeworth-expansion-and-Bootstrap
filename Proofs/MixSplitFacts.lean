import MixSplitCore
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient OperatorCylinder Real MeasureTheory
  ProbabilityTheory Filter Finset
open scoped BigOperators Matrix
variable {p : ℕ}

open PositiveScalar (normalRef normal_moment_24)

theorem std_cross (i j : Fin p) :
    (∫ x, x i * x j ∂stdLaw p) = if i = j then (1:ℝ) else 0 := by
  by_cases same : i=j
  · subst j
    have m : MeasurePreserving (fun z : Vec p => z i) (stdLaw p) normalRef :=
      PositiveScalar.eval_preserve normalRef i
    have h := integral_map (μ:=stdLaw p) m.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x:ℝ=>x^2) _ by fun_prop)
    rw [m.map_eq] at h
    simpa [pow_two] using h.symm.trans normal_moment_24.1
  rw [if_neg same]
  let g : Fin p → ℝ → ℝ := fun k v => if i=k then -v else v
  have pr (k : Fin p) : MeasurePreserving (g k) normalRef normalRef := by
    by_cases e : i = k
    · simpa [g,e,normalRef] using CentralCube.scalar_reflection
    · simpa [g,e,id] using MeasurePreserving.id normalRef
  let f := fun x : Vec p => fun k => g k (x k)
  have mp : MeasurePreserving f (stdLaw p) (stdLaw p) :=
    measurePreserving_pi (fun _ : Fin p => normalRef) (fun _ => normalRef) pr
  have h := integral_map (μ:=stdLaw p) mp.measurable.aemeasurable
    (show Measurable (fun x : Vec p => x i * x j) by fun_prop).aestronglyMeasurable
  rw [mp.map_eq] at h
  simp only [f,g,if_pos rfl,if_neg same,neg_mul,integral_neg] at h
  linarith

theorem std_prod_int (i j : Fin p) :
    Integrable (fun x => x i * x j) (stdLaw p) := by
  have sq (k : Fin p) : Integrable (fun x => x k ^ 2) (stdLaw p) :=
    Integrable.of_integral_ne_zero (by simp_rw [pow_two]; rw [std_cross]; simp)
  have m (k : Fin p) : MemLp (fun x => x k) 2 (stdLaw p) :=
    (memLp_two_iff_integrable_sq (measurable_pi_apply k).aestronglyMeasurable).mpr (sq k)
  exact (m i).integrable_mul (m j)

theorem gauss_cov (A : Matrix (Fin p) (Fin p) ℝ) (i j : Fin p) :
    correl (gaussLaw A) i j = ∑ l, A i l * A j l := by
  change (∫ x : Vec p, x i * x j ∂(stdLaw p).map A.mulVec) = _
  rw [integral_map (mat_meas A).aemeasurable
    (show Measurable (fun x : Vec p => x i * x j) by fun_prop).aestronglyMeasurable]
  let f := fun (l k : Fin p) (x : Vec p) => (A i l * A j k) * (x l * x k)
  have fi (l k : Fin p) : Integrable (f l k) (stdLaw p) :=
    (std_prod_int l k).const_mul _
  have eq (x : Vec p) : (A.mulVec x i)*(A.mulVec x j) = ∑ l, ∑ k, f l k x := by
    unfold Matrix.mulVec dotProduct
    rw [sum_mul]
    apply sum_congr rfl; intro l _
    rw [mul_sum]
    apply sum_congr rfl; intro k _
    dsimp [f]
    ring
  simp_rw [eq]
  rw [integral_finset_sum _ (fun l _ => integrable_finset_sum _ (fun k _ => fi l k))]
  apply sum_congr rfl; intro l _
  rw [integral_finset_sum _ (fun k _ => fi l k)]
  simp [f,integral_const_mul,std_cross]

theorem gauss_facts (q : ℝ) (hq : 0 ≤ q) (p : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (P : RowLaw p) (A : Matrix (Fin p) (Fin p) ℝ),
      standardRows P → (∀ i j, (∑ l, A i l * A j l) = correl P i j) →
      standardRows (gaussLaw A) ∧ correl (gaussLaw A) = correl P ∧ momentBound (gaussLaw A) q M := by
  have e (t : ℝ) : Integrable (fun x : ℝ => exp (t*x)) normalRef := by
    have mg : (∫ x : ℝ, exp (t*x) ∂normalRef) = exp (t^2/2) := by
      simpa [mgf] using (mgf_gaussianReal (X:=id) (p:=normalRef) (μ:=0) (v:=1) Measure.map_id t)
    exact Integrable.of_integral_ne_zero (by rw [mg]; positivity)
  let f := fun x : ℝ => |x|^q
  have hi : Integrable f normalRef :=
    integrable_rpow_abs_of_integrable_exp_mul (X:=id) (t:=(1:ℝ)) one_ne_zero (e 1) (e (-1)) hq
  refine ⟨∫ x, f x ∂normalRef, integral_nonneg (fun x => rpow_nonneg (abs_nonneg _) _),?_⟩
  intro P A std fac
  have cov : correl (gaussLaw A) = correl P := by
    ext i j
    exact (gauss_cov A i j).trans (fac i j)
  have diag (j : Fin p) : (A*A.transpose) j j=1 := (fac j j).trans (std j).2
  let μ := (gaussLaw A : Measure (Vec p))
  have m (j : Fin p) : MeasurePreserving (fun x : Vec p => x j) μ normalRef :=
    ⟨measurable_pi_apply j, ProjectedSandwich.factorLaw_marginal A diag j⟩
  refine ⟨?_,cov,?_⟩
  · intro j
    refine ⟨?_, by rw [cov];exact (std j).2⟩
    have z := CentralCube.scalar_reflection.integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun x : ℝ => x)
    rw [integral_neg] at z
    have z0 : (∫ x : ℝ, x ∂normalRef) = 0 := by unfold normalRef; linarith
    have h := integral_map (μ:=μ) (m j).measurable.aemeasurable
      (show Measurable (fun x : ℝ => x) by fun_prop).aestronglyMeasurable
    rw [(m j).map_eq,z0] at h
    exact h.symm
  · intro j
    have fm : Measurable f := by unfold f; fun_prop
    have ii := ((m j).integrable_comp (g:=f) fm.aestronglyMeasurable).mpr hi
    have h := integral_map (μ:=μ) (m j).measurable.aemeasurable fm.aestronglyMeasurable
    rw [(m j).map_eq] at h
    exact ⟨ii,h.symm.le⟩

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.gauss_facts
