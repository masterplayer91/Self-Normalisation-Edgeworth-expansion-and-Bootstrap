import ScatterGapAlgebra
import ReservoirSplit
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open TrueBoundedComponent Experiments Specification EmpiricalTwoBands EmpiricalOrdinary PolynomialBandShift
variable {n p:ℕ}[NeZero n]
def keptAmp (K:ℝ)(z:Rows n p):ℝ:=(indexLaw n).real (keptIndices K z)
def firstMom(K:ℝ)(z:Rows n p)(j:Fin p):ℝ:=ravg (trimTerm K (none,some j)) z
def secondMom(K:ℝ)(z:Rows n p)(j k:Fin p):ℝ:=ravg (trimTerm K (some j,some k)) z
def stdKept (K:ℝ)(z:Rows n p)(i:Fin n):EV p:=(EuclideanSpace.equiv (Fin p) ℝ).symm
  (fun j=>z i j-firstMom K z j/keptAmp K z)
def stdKeptLaw (K:ℝ)(z:Rows n p):Measure (EV p):=(coreLaw K z).map (stdKept K z)
instance (K:ℝ)(z:Rows n p):IsProbabilityMeasure (stdKeptLaw K z):=isProbabilityMeasure_map (measurable_of_finite _).aemeasurable

theorem amp_formula (K:ℝ)(z:Rows n p):keptAmp K z=ravg (trimTerm K (none,none)) z:=by
  rw [keptAmp,←integral_indicator_one (Set.toFinite _).measurableSet,index_real]
  unfold TrueBoundedComponent.markFrac ravg;congr 1;apply sum_congr rfl;intro i _
  by_cases h:‖z i‖≤K <;> simp [keptIndices,trimTerm,rawTerm,factor,Set.indicator,h]

theorem integral_core_term (K:ℝ)(z:Rows n p)(t:Term p)(wp:0<keptAmp K z):
    (∫i,rawTerm t (z i) ∂coreLaw K z)=ravg (trimTerm K t) z/keptAmp K z:=by
  let S:=keptIndices K z
  have nz:(indexLaw n) S≠0:=fun h=>by apply wp.ne';simp [keptAmp,←show S=keptIndices K z from rfl,measureReal_def,h]
  unfold coreLaw conditional;rw [if_neg nz,integral_smul_measure,ENNReal.toReal_inv,←integral_indicator (Set.toFinite _).measurableSet,index_real]
  change _ • _ = _
  have took:(keptIndices K z).indicator (fun i=>rawTerm t (z i))=fun i=>trimTerm K t (z i):=by
    ext i;by_cases b:‖z i‖≤K <;>simp [keptIndices,trimTerm,Set.indicator,b]
  rw [took,smul_eq_mul,div_eq_inv_mul];rfl

private theorem finite_int (K:ℝ)(z:Rows n p)(f:Fin n→ℝ):Integrable f (coreLaw K z):=by
  classical
  obtain ⟨i,_,h⟩:=exists_max_image univ (fun i=>|f i|) univ_nonempty
  exact (integrable_const (μ:=coreLaw K z) |f i|).mono' (measurable_of_finite _).aestronglyMeasurable (ae_of_all _ (fun j=>h _ (mem_univ j)))

theorem mean_kept (K:ℝ)(z:Rows n p)(j:Fin p)(wp:0<keptAmp K z):
    ∫i,z i j ∂coreLaw K z=firstMom K z j/keptAmp K z:=by
  simpa [firstMom,rawTerm,factor] using integral_core_term K z (none,some j) wp

theorem second_kept (K:ℝ)(z:Rows n p)(j k:Fin p)(wp:0<keptAmp K z):
    ∫i,z i j*z i k ∂coreLaw K z=secondMom K z j k/keptAmp K z:=
  integral_core_term K z (some j,some k) wp

theorem kept_in (K:ℝ)(z:Rows n p)(wp:0<keptAmp K z):∀ᵐ i ∂coreLaw K z,‖z i‖≤K:=by
  have nz:(indexLaw n) (keptIndices K z)≠0:=by intro h;apply wp.ne';simp [keptAmp,measureReal_def,h]
  unfold coreLaw conditional;rw [if_neg nz];apply Measure.smul_absolutelyContinuous.ae_le
  exact ae_restrict_mem (Set.toFinite _).measurableSet

theorem kept_compact (K:ℝ)(z:Rows n p)(wp:0<keptAmp K z):
    ∀ᵐ y ∂stdKeptLaw K z,‖y‖≤sqrt p*(2*K):=by
  let μ:=coreLaw K z
  have good:=kept_in K z wp
  have K0:0≤K:=by obtain ⟨i,hi⟩:=good.exists;exact (norm_nonneg _).trans hi
  have me (j:Fin p):|firstMom K z j/keptAmp K z|≤K:=by
    rw [←mean_kept K z j wp,←Real.norm_eq_abs]
    have b:∀ᵐ i ∂μ,‖z i j‖≤K:=by filter_upwards [good] with i hi;exact (norm_le_pi_norm _ _).trans hi
    simpa using norm_integral_le_of_norm_le_const b
  apply (ae_map_iff (measurable_of_finite _).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2
  filter_upwards [good] with i hi
  apply (sup_bounds (stdKept K z i)).2.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by linarith)).2
  intro j
  change |z i j-firstMom K z j/keptAmp K z|≤_
  have b:|z i j|≤K:=by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (z i) j).trans hi
  exact (abs_sub ..).trans (by linarith [me j])

theorem affine_means (K:ℝ)(z:Rows n p)(u:V p)(wp:0<keptAmp K z):
    (∫i,lin (z i) u ∂coreLaw K z)=lin (firstMom K z) u/keptAmp K z ∧
    (∫i,(lin (z i) u)^2 ∂coreLaw K z)=form (secondMom K z) u/keptAmp K z:=by
  let μ:=coreLaw K z
  constructor
  · unfold lin;rw [integral_finset_sum _ (fun j _=>finite_int K z (fun i=>u j*z i j)),sum_div]
    apply sum_congr rfl;intro j _
    rw [integral_const_mul,mean_kept K z j wp];ring
  · have id(i:Fin n):(lin (z i) u)^2=∑j,∑l,u j*(z i j*z i l)*u l:=by
      unfold lin;rw [sq,sum_mul_sum];apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro l _;ring
    simp_rw [id];rw [integral_finset_sum _ (fun j _=>finite_int K z (fun i=>∑l,u j*(z i j*z i l)*u l)),form,sum_div]
    apply sum_congr rfl;intro j _
    rw [integral_finset_sum _ (fun l _=>finite_int K z (fun i=>u j*(z i j*z i l)*u l)),sum_div]
    apply sum_congr rfl;intro l _
    rw [integral_mul_const,integral_const_mul,second_kept K z j l wp];ring

theorem centered_id (K:ℝ)(z:Rows n p)(u:EV p)(wp:0<keptAmp K z):
    (∫y,⟪y,u⟫ ∂stdKeptLaw K z)=0 ∧
    (∫y,(⟪y,u⟫)^2 ∂stdKeptLaw K z)=form (secondMom K z) (fun j=>u j)/keptAmp K z-(lin (firstMom K z) (fun j=>u j)/keptAmp K z)^2:=by
  let a:V p:=fun j=>u j
  let A:=fun i:Fin n=>lin (z i) a
  let M:=lin (firstMom K z) a/keptAmp K z
  have av:=affine_means K z a wp
  have atp(i:Fin n):⟪stdKept K z i,u⟫=A i-M:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑j,u j*(z i j-firstMom K z j/keptAmp K z))=_
    dsimp [A,M,lin,a];simp [mul_sub,sum_sub_distrib,←mul_div_assoc,←sum_div]
  have im:=measurable_of_finite (stdKept K z)
  unfold stdKeptLaw
  rw [integral_map im.aemeasurable (show Continuous (fun y:EV p=>⟪y,u⟫) by fun_prop).measurable.aestronglyMeasurable,
      integral_map im.aemeasurable (show Continuous (fun y:EV p=>(⟪y,u⟫)^2) by fun_prop).measurable.aestronglyMeasurable]
  simp_rw [atp]
  constructor
  · rw [integral_sub (finite_int ..) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul];exact sub_eq_zero.mpr av.1
  · simp_rw [show ∀i:Fin n,(A i-M)^2=(A i)^2-(2*M)*(A i)+M^2 by intro i;ring]
    rw [integral_add (finite_int ..) (integrable_const _),integral_sub (finite_int ..) (finite_int ..),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    change _=_
    rw [show (∫i,A i ∂coreLaw K z)=M from av.1,show (∫i,(A i)^2 ∂coreLaw K z)=_ from av.2]
    dsimp [M,a];ring

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.centered_id
