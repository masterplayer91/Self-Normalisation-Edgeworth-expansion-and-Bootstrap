import CenteredPopulation
import FaceCoreParents
import ActualOrthantGaussian
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical Matrix RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary EmpiricalThird PolynomialBandShift ProjectedSandwich ShiftedInversion EmpiricalCalibration
variable {p:ℕ}[NeZero p]

def gaussParent (A:Matrix (Fin p) (Fin p) ℝ):RowLaw p:=⟨factorLaw A,inferInstance⟩
theorem factor_m(A:Matrix (Fin p) (Fin p) ℝ):Measurable A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop

theorem factor_parents (A:Matrix (Fin p) (Fin p) ℝ){Λ:ℝ}(diagA:∀i,(A*A.transpose) i i≤Λ):
    momentBound (gaussParent A) 3 (((p:ℝ)*sqrt Λ)^3*(p*4)) ∧
    (∀i,(∫y:Vec p,y i ∂(gaussParent A:Measure (Vec p)))=0) ∧
    correl (gaussParent A)=A*A.transpose:=by
  have pmap:((gaussParent A:RowLaw p):Measure (Vec p))=(freq p).map A.mulVec:=rfl
  have rb:=gaussian_third_uniform A diagA
  have ac(i:Fin p)(z:Vec p):A.mulVec z i=gaussLin (A i) z:=by simp [Matrix.mulVec,dotProduct,gaussLin,Occupancy.aff]
  constructor
  · intro i
    let f:=fun z:Vec p=>|z i|^3
    have fm:Measurable f:=by dsimp [f];fun_prop
    have b(z:Vec p): f (A.mulVec z)≤‖A.mulVec z‖^3:=pow_le_pow_left₀ (abs_nonneg _) (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm (A.mulVec z) i) 3
    have im:Integrable (fun z=>f (A.mulVec z)) (freq p):=rb.1.mono' (fm.comp (factor_m A)).aestronglyMeasurable
      (ae_of_all _ (fun z=>by rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f (A.mulVec z) from pow_nonneg (abs_nonneg _) 3)];exact b z))
    simp only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,pmap]
    refine ⟨(integrable_map_measure fm.aestronglyMeasurable (factor_m A).aemeasurable).2 im,?_⟩
    rw [integral_map (factor_m A).aemeasurable fm.aestronglyMeasurable];exact (integral_mono im rb.1 b).trans rb.2
  · constructor
    · intro i;rw [pmap,integral_map (factor_m A).aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
      simp_rw [ac];exact (gaussian_linear_moments (A i) (A i)).2.2.1
    · ext i j;unfold correl;rw [pmap,integral_map (factor_m A).aemeasurable (show Measurable (fun z:Vec p=>z i*z j) by fun_prop).aestronglyMeasurable]
      simp_rw [ac];exact (gaussian_linear_moments (A i) (A j)).2.2.2

/-- A certified mass-one-half component of every covariance-matched Gaussian
factor, with all smoothing constants chosen before the parent and its factor.
The selection is an ordinary measurable cutoff on the actual Gaussian seed. -/
theorem gaussian_seed_core (p:ℕ)[NeZero p]{κ Λ:ℝ}(kp:0<κ):
    ∃K:ℝ,1≤K ∧ ∀P:RowLaw p,spectralBounds P κ Λ→
      ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→(∀i,(A*A.transpose) i i≤Λ)→
      let S:=A.mulVec ⁻¹'PopulationCore.ballK K
      1/2≤(freq p).real S ∧ ∃c:EV p,
      coreProperty ((conditional (freq p) S).map (fun z=>toEucl (A.mulVec z)-c)) (sqrt p*(2*K)) (κ/2):=by
  let M:=((p:ℝ)*sqrt Λ)^3*(p*4)
  obtain ⟨K,k1,seed⟩:=PopulationCore.centered_covariance_core p (Λ:=Λ) kp (show 0≤M by dsimp [M];positivity)
  refine ⟨K,k1,?_⟩
  intro P spec A fac dg S
  let Q:=gaussParent A
  have pm:(freq p).map A.mulVec=(Q:Measure (Vec p)):=rfl
  obtain ⟨mom,mean,mat⟩:=factor_parents A dg
  have eq:correl Q=correl P:=mat.trans fac
  have sp:spectralBounds Q κ Λ:=by simpa only [spectralBounds,eq] using spec
  obtain ⟨mass,supp,cent,low⟩:=seed Q mean mom sp
  have sm:=PopulationCore.msBall (p:=p) K
  have pmass:(freq p).real S=PopulationCore.keptAmp K Q:=by
    unfold PopulationCore.keptAmp;rw [←pm];simp only [measureReal_def,Measure.map_apply (factor_m A) sm];rfl
  let c:=toEucl (fun j=>PopulationCore.firstMom K Q j/PopulationCore.keptAmp K Q)
  refine ⟨mass.trans_eq pmass.symm,c,?_⟩
  letI:IsProbabilityMeasure (Q:Measure (Vec p)):=Q.2
  have co: (conditional (freq p) S).map A.mulVec=PopulationCore.coreLaw K Q:=conditional_map _ _ _ (factor_m A) pm _ sm
  have Z:(fun z=>toEucl (A.mulVec z)-c)=PopulationCore.stdKept K Q ∘ A.mulVec:=by rfl
  rw [Z,←Measure.map_map (PopulationCore.mstd K Q) (factor_m A),co]
  exact ⟨supp,cent,low⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.gaussian_seed_core
