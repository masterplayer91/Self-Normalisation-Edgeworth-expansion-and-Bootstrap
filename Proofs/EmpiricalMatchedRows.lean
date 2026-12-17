import PopulationMatchedRows
open MeasureTheory Set Finset Real
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCalibration
open Experiments Specification
variable {p:ℕ} {Ω:Type*} [MeasurableSpace Ω]

/-- Second moments under a generating measure give a positive semidefinite
matrix, even if the parent array has repeated or collinear rows. -/
theorem integral_gram_factor (μ:Measure Ω) (y:Ω→Vec p)
    (lp:∀j,MemLp (fun x=>y x j) 2 μ) :
    ∃ A:Matrix (Fin p) (Fin p) ℝ, ∀i j, (∑k,A i k*A j k)=∫x,y x i*y x j ∂μ := by
  let R:Matrix (Fin p) (Fin p) ℝ := fun i j=>∫x,y x i*y x j ∂μ
  have ps:R.PosSemidef := by
    constructor
    · change R.conjTranspose=R
      rw [Matrix.conjTranspose_eq_transpose_of_trivial]
      ext i j
      simp [R,mul_comm,Matrix.transpose_apply]
    · intro z
      rw [star_trivial z]
      have ii (i j:Fin p):Integrable (fun x=>(z i*z j)*(y x i*y x j)) μ :=
        ((lp i).integrable_mul (lp j)).const_mul _
      have eq : dotProduct z (R.mulVec z) = ∫ x,(∑i,z i*y x i)^2 ∂μ := by
        have e (x:Ω) : (∑i,z i*y x i)^2 = ∑ i,∑j,(z i*z j)*(y x i*y x j) := by
          simp only [pow_two,Finset.sum_mul,Finset.mul_sum]
          apply Finset.sum_congr rfl;intro i _
          apply Finset.sum_congr rfl;intro j _
          ring
        simp_rw [e]
        rw [integral_finset_sum _ (fun i _=>integrable_finset_sum _ (fun j _=>ii i j))]
        unfold dotProduct Matrix.mulVec
        simp only [dotProduct,Finset.mul_sum]
        apply Finset.sum_congr rfl;intro i _
        rw [integral_finset_sum _ (fun j _=>ii i j)]
        apply Finset.sum_congr rfl;intro j _
        rw [integral_const_mul];dsimp only [R];ring
      rw [eq];exact integral_nonneg (fun x=>sq_nonneg _)
  have tr : ps.sqrt.transpose=ps.sqrt := by
    rw [←Matrix.conjTranspose_eq_transpose_of_trivial]
    exact ps.posSemidef_sqrt.1
  refine ⟨ps.sqrt,?_⟩
  have fact:ps.sqrt*ps.sqrt.transpose=R := by rw [tr,ps.sqrt_mul_self]
  intro i j;exact congrFun (congrFun fact i) j

/-- Coupling for any centered row generator. Instantiation on the finite
conditional parent measures below does not require dividing by a sample variance. -/
theorem matched_centered_generator (μ:Measure Ω) [IsProbabilityMeasure μ] (y:Ω→Vec p)
    (lp:∀j,MemLp (fun x=>y x j) 2 μ) (mean:∀j,(∫x,y x j ∂μ)=0)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U:Fin p→E) (S:Fin p→Fin p→E) (higher:Bool→(Ω×Vec p)→E) :
    ∃ A:Matrix (Fin p) (Fin p) ℝ, (∀i j,(∑k,A i k*A j k)=∫x,y x i*y x j ∂μ) ∧
      let joint:=μ.prod (Occupancy.gaussianColumn p)
      MatchedPrimitives joint (liftedPair joint (fun x=>y x.1) (fun x i=>gaussLin (A i) x.2) U S higher) := by
  obtain ⟨A,fac⟩:=integral_gram_factor μ y lp
  refine ⟨A,fac,?_⟩
  let γ:=Occupancy.gaussianColumn p
  have first : MeasurePreserving Prod.fst (μ.prod γ) μ := ⟨measurable_fst,by simp [γ]⟩
  have second : MeasurePreserving Prod.snd (μ.prod γ) γ := ⟨measurable_snd,by simp⟩
  have fstInt {f:Ω→ℝ} (h:Integrable f μ) := (first.integrable_comp h.aestronglyMeasurable).2 h
  have sndInt {f:Vec p→ℝ} (h:Integrable f γ) := (second.integrable_comp h.aestronglyMeasurable).2 h
  apply matched_lifted_pair
  · intro i; exact fstInt ((lp i).integrable (by norm_num))
  · intro i; exact sndInt (gaussian_linear_moments (A i) (A i)).1
  · intro i j; exact fstInt ((lp i).integrable_mul (lp j))
  · intro i j; exact sndInt (gaussian_linear_moments (A i) (A j)).2.1
  · intro i
    rw [integral_fun_fst (fun x=>y x i),integral_fun_snd (gaussLin (A i))]
    simp only [measureReal_univ_eq_one,one_smul];exact (mean i).trans (gaussian_linear_moments (A i) (A i)).2.2.1.symm
  · intro i j
    rw [integral_fun_fst (fun x=>y x i*y x j),integral_fun_snd (fun z=>gaussLin (A i) z*gaussLin (A j) z)]
    simp only [measureReal_univ_eq_one,one_smul]
    rw [(gaussian_linear_moments (A i) (A j)).2.2.2];exact (fac i j).symm

abbrev rowIndex (n:ℕ) [NeZero n] := (PMF.uniformOfFintype (Fin n)).toMeasure

/-- The exact empirical row law used in every resampling generation satisfies
the moment matching identities, pointwise for every possible observed array. -/
theorem fitted_parent_matched {n p:ℕ} [NeZero n] (x:Rows n p)
    {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U:Fin p→E) (S:Fin p→Fin p→E) (higher:Bool→(Fin n×Vec p)→E) :
    ∃ A:Matrix (Fin p) (Fin p) ℝ,
      (∀i j,(∑k,A i k*A j k)=∫r,centered x r i*centered x r j ∂rowIndex n) ∧
      let joint:=(rowIndex n).prod (Occupancy.gaussianColumn p)
      MatchedPrimitives joint (liftedPair joint (fun z=>centered x z.1) (fun z i=>gaussLin (A i) z.2) U S higher) := by
  apply matched_centered_generator
  · intro i
    apply (memLp_two_iff_integrable_sq (measurable_of_finite _).aestronglyMeasurable).2
    exact Integrable.of_finite
  · intro i
    rw [PMF.integral_eq_sum]
    simp only [PMF.uniformOfFintype_apply,Fintype.card_fin,ENNReal.toReal_inv,ENNReal.toReal_natCast,smul_eq_mul,←Finset.mul_sum]
    have hn:(n:ℝ)≠0:=by exact_mod_cast NeZero.ne n
    simp [centered,Finset.sum_sub_distrib,hn]
    field_simp
end SelfNormalized.EmpiricalCalibration
#print axioms SelfNormalized.EmpiricalCalibration.fitted_parent_matched
