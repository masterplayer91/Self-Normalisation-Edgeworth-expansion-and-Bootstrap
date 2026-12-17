import NoGapReservoir
open MeasureTheory Real Set Finset
open scoped BigOperators ENNReal Classical RealInnerProductSpace
noncomputable section
namespace SelfNormalized.EmpiricalReservoir.PopulationCore
open TrueBoundedComponent Experiments Specification EmpiricalTwoBands EmpiricalOrdinary PolynomialBandShift
variable {p:ℕ}
def ballK (K:ℝ):Set (V p):={x|‖x‖≤K}
theorem msBall(K:ℝ):MeasurableSet (ballK (p:=p) K):=measurableSet_le measurable_id.norm measurable_const
def coreLaw (K:ℝ)(P:RowLaw p):Measure (V p):=letI:IsProbabilityMeasure (P:Measure (V p)):=P.2; conditional (P:Measure (V p)) (ballK K)
instance core_prob(K:ℝ)(P:RowLaw p):IsProbabilityMeasure (coreLaw K P):=by
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2;unfold coreLaw;infer_instance
def keptAmp(K:ℝ)(P:RowLaw p):ℝ:=(P:Measure (V p)).real (ballK K)
def firstMom(K:ℝ)(P:RowLaw p)(j:Fin p):ℝ:=∫x,trimTerm K (none,some j) x ∂(P:Measure (V p))
def secondMom(K:ℝ)(P:RowLaw p)(j l:Fin p):ℝ:=∫x,trimTerm K (some j,some l) x ∂(P:Measure (V p))
def stdKept(K:ℝ)(P:RowLaw p)(i:V p):EV p:=(EuclideanSpace.equiv (Fin p) ℝ).symm (fun j=>i j-firstMom K P j/keptAmp K P)
theorem mstd(K:ℝ)(P:RowLaw p):Measurable (stdKept K P):=by unfold stdKept;apply (EuclideanSpace.equiv (Fin p) ℝ).symm.continuous.measurable.comp;fun_prop
def stdKeptLaw(K:ℝ)(P:RowLaw p):Measure (EV p):=(coreLaw K P).map (stdKept K P)
instance (K:ℝ)(P:RowLaw p):IsProbabilityMeasure (stdKeptLaw K P):=isProbabilityMeasure_map (mstd K P).aemeasurable

theorem amp_formula (K:ℝ)(P:RowLaw p):keptAmp K P=∫x,trimTerm K (none,none) x ∂(P:Measure (V p)):=by
  rw [keptAmp,←integral_indicator_one (msBall K)];apply integral_congr_ae;filter_upwards with x
  by_cases h:‖x‖≤K <;> simp [ballK,trimTerm,rawTerm,factor,Set.indicator,h]

theorem integral_core_term (K:ℝ)(P:RowLaw p)(t:Term p)(wp:0<keptAmp K P):
    (∫i,rawTerm t i ∂coreLaw K P)=(∫x,trimTerm K t x ∂(P:Measure (V p)))/keptAmp K P:=by
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have nz:(P:Measure (V p)) (ballK K)≠0:=fun h=>by apply wp.ne';simp [keptAmp,measureReal_def,h]
  unfold coreLaw conditional;rw [if_neg nz,integral_smul_measure,ENNReal.toReal_inv,←integral_indicator (msBall K)]
  change _ • _ = _
  have took:(ballK K).indicator (rawTerm t)=trimTerm K t:=by
    ext i;by_cases b:‖i‖≤K <;>simp [ballK,trimTerm,Set.indicator,b]
  rw [took,smul_eq_mul,div_eq_inv_mul];rfl

private theorem pol_int (K:ℝ)(P:RowLaw p)(wp:0<keptAmp K P)(f:V p→ℝ)(fc:Continuous f):Integrable f (coreLaw K P):=by
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have nz:(P:Measure (V p)) (ballK K)≠0:=fun h=>by apply wp.ne';simp [keptAmp,measureReal_def,h]
  unfold coreLaw conditional;rw [if_neg nz]
  apply Integrable.smul_measure _ (ENNReal.inv_ne_top.mpr nz)
  have eq:ballK K=Metric.closedBall (0:V p) K:=by ext x;simp [ballK,dist_eq_norm]
  rw [eq];exact fc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
theorem mean_kept (K:ℝ)(P:RowLaw p)(j:Fin p)(wp:0<keptAmp K P):
    ∫i,i j ∂coreLaw K P=firstMom K P j/keptAmp K P:=by
  simpa [firstMom,rawTerm,factor] using integral_core_term K P (none,some j) wp

theorem second_kept (K:ℝ)(P:RowLaw p)(j k:Fin p)(wp:0<keptAmp K P):
    ∫i,i j*i k ∂coreLaw K P=secondMom K P j k/keptAmp K P:=
  integral_core_term K P (some j,some k) wp

theorem kept_in (K:ℝ)(P:RowLaw p)(wp:0<keptAmp K P):∀ᵐ i ∂coreLaw K P,‖i‖≤K:=by
  have nz:(P:Measure (V p)) (ballK K)≠0:=by intro h;apply wp.ne';simp [keptAmp,measureReal_def,h]
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  unfold coreLaw conditional;rw [if_neg nz];apply Measure.smul_absolutelyContinuous.ae_le
  exact ae_restrict_mem (msBall K)

theorem kept_compact (K:ℝ)(P:RowLaw p)(wp:0<keptAmp K P):
    ∀ᵐ y ∂stdKeptLaw K P,‖y‖≤sqrt p*(2*K):=by
  let μ:=coreLaw K P
  have good:=kept_in K P wp
  have K0:0≤K:=by obtain ⟨i,hi⟩:=good.exists;exact (norm_nonneg _).trans hi
  have me (j:Fin p):|firstMom K P j/keptAmp K P|≤K:=by
    rw [←mean_kept K P j wp,←Real.norm_eq_abs]
    have b:∀ᵐ i ∂μ,‖i j‖≤K:=by filter_upwards [good] with i hi;exact (norm_le_pi_norm _ _).trans hi
    simpa using norm_integral_le_of_norm_le_const b
  apply (ae_map_iff (mstd K P).aemeasurable (measurableSet_le measurable_id.norm measurable_const)).2
  filter_upwards [good] with i hi
  apply (sup_bounds (stdKept K P i)).2.trans
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (pi_norm_le_iff_of_nonneg (by linarith)).2
  intro j
  change |i j-firstMom K P j/keptAmp K P|≤_
  have b:|i j|≤K:=by simpa only [Real.norm_eq_abs] using (norm_le_pi_norm i j).trans hi
  exact (abs_sub ..).trans (by linarith [me j])

theorem affine_means (K:ℝ)(P:RowLaw p)(u:V p)(wp:0<keptAmp K P):
    (∫i,lin (i) u ∂coreLaw K P)=lin (firstMom K P) u/keptAmp K P ∧
    (∫i,(lin (i) u)^2 ∂coreLaw K P)=form (secondMom K P) u/keptAmp K P:=by
  let μ:=coreLaw K P
  constructor
  · unfold lin;rw [integral_finset_sum _ (fun j _=>pol_int K P wp _ (by fun_prop)),sum_div]
    apply sum_congr rfl;intro j _
    rw [integral_const_mul,mean_kept K P j wp];ring
  · have id(i:V p):(lin (i) u)^2=∑j,∑l,u j*(i j*i l)*u l:=by
      unfold lin;rw [sq,sum_mul_sum];apply sum_congr rfl;intro j _
      apply sum_congr rfl;intro l _;ring
    simp_rw [id];rw [integral_finset_sum _ (fun j _=>pol_int K P wp _ (by fun_prop)),form,sum_div]
    apply sum_congr rfl;intro j _
    rw [integral_finset_sum _ (fun l _=>pol_int K P wp _ (by fun_prop)),sum_div]
    apply sum_congr rfl;intro l _
    rw [integral_mul_const,integral_const_mul,second_kept K P j l wp];ring

theorem centered_id (K:ℝ)(P:RowLaw p)(u:EV p)(wp:0<keptAmp K P):
    (∫y,⟪y,u⟫ ∂stdKeptLaw K P)=0 ∧
    (∫y,(⟪y,u⟫)^2 ∂stdKeptLaw K P)=form (secondMom K P) (fun j=>u j)/keptAmp K P-(lin (firstMom K P) (fun j=>u j)/keptAmp K P)^2:=by
  let a:V p:=fun j=>u j
  let A:=fun i:V p=>lin (i) a
  let M:=lin (firstMom K P) a/keptAmp K P
  have av:=affine_means K P a wp
  have atp(i:V p):⟪stdKept K P i,u⟫=A i-M:=by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change (∑j,u j*(i j-firstMom K P j/keptAmp K P))=_
    dsimp [A,M,lin,a];simp [mul_sub,sum_sub_distrib,←mul_div_assoc,←sum_div]
  have im:=mstd K P
  unfold stdKeptLaw
  rw [integral_map im.aemeasurable (show Continuous (fun y:EV p=>⟪y,u⟫) by fun_prop).measurable.aestronglyMeasurable,
      integral_map im.aemeasurable (show Continuous (fun y:EV p=>(⟪y,u⟫)^2) by fun_prop).measurable.aestronglyMeasurable]
  simp_rw [atp]
  constructor
  · rw [integral_sub (pol_int K P wp _ (by dsimp only [A,lin];fun_prop)) (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul];exact sub_eq_zero.mpr av.1
  · simp_rw [show ∀i:V p,(A i-M)^2=(A i)^2-(2*M)*(A i)+M^2 by intro i;ring]
    rw [integral_add (pol_int K P wp _ (by dsimp only [A,lin];fun_prop)) (integrable_const _),integral_sub (pol_int K P wp _ (by dsimp only [A,lin];fun_prop)) (pol_int K P wp _ (by dsimp only [A,lin];fun_prop)),integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul]
    change _=_
    rw [show (∫i,A i ∂coreLaw K P)=M from av.1,show (∫i,(A i)^2 ∂coreLaw K P)=_ from av.2]
    dsimp [M,a];ring


/-- A bounded nondegenerate component of the population row law. The cutoff
and the lower covariance are uniform over the whole marginal-third-moment
class. No extra frequency or density hypotheses are made. -/
theorem population_covariance_core (p:ℕ)[NeZero p]{κ Λ M:ℝ}(kp:0<κ)(mp:0≤M):
    ∃K:ℝ,1≤K ∧ ∀P:RowLaw p,standardRows P→momentBound P 3 M→spectralBounds P κ Λ→
      1/2≤keptAmp K P ∧ (∀ᵐ y ∂stdKeptLaw K P,‖y‖≤sqrt p*(2*K)) ∧
      (∀u:EV p,∫y,⟪y,u⟫ ∂stdKeptLaw K P=0) ∧
      (∀u:EV p,κ/2*‖u‖^2≤∫y,(⟪y,u⟫)^2 ∂stdKeptLaw K P):=by
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  let e:=min (1/4:ℝ) (κ/(6*p))
  have ep:0<e:=lt_min (by norm_num) (div_pos kp (by positivity))
  have e1:e≤1/4:=min_le_left _ _
  have eκ:6*(p:ℝ)*e≤κ:=by rw [mul_comm];exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let K:=1+(p:ℝ)*M/e
  have K1:1≤K:=by dsimp only [K];linarith [div_nonneg (mul_nonneg pp.le mp) ep.le]
  have kpos:0<K:=by linarith
  have cost:(p:ℝ)*M/K≤e:=by
    rw [div_le_iff₀ kpos];dsimp only [K];field_simp [ep.ne'];nlinarith
  refine ⟨K,K1,?_⟩
  intro P std mom spec
  letI:IsProbabilityMeasure (P:Measure (V p)):=P.2
  have q(t:Term p):|(∫x,trimTerm K t x ∂(P:Measure (V p)))-(∫x,rawTerm t x ∂(P:Measure (V p)))|≤e:=(pop_trim P mom K1 t).trans cost
  have amp:|keptAmp K P-1|≤e:=by
    rw [amp_formula];simpa [rawTerm,factor] using q (none,none)
  have wlo:1/2≤keptAmp K P:=by linarith [(abs_le.mp amp).1]
  have wp:0<keptAmp K P:=by linarith
  have wu:keptAmp K P≤1:=(measureReal_mono (Set.subset_univ _)).trans_eq measureReal_univ_eq_one
  have small(j:Fin p):|firstMom K P j|≤e:=by simpa [rawTerm,factor,(std j).1,firstMom] using q (none,some j)
  have close(i j:Fin p):|secondMom K P i j-correl P i j|≤e:=q (some i,some j)
  have normEq(u:EV p):‖u‖^2=energy (fun i=>u i):=by rw [EuclideanSpace.norm_eq,Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))];simp [energy,Real.norm_eq_abs]
  refine ⟨wlo,kept_compact K P wp,fun u=>(centered_id K P u wp).1,?_⟩
  intro u;rw [normEq,(centered_id K P u wp).2]
  exact normalized_form (secondMom K P) (correl P) (firstMom K P) (fun v=>(spec v).1) ep.le (by linarith) eκ wlo wu close small _
end SelfNormalized.EmpiricalReservoir.PopulationCore
#print axioms SelfNormalized.EmpiricalReservoir.PopulationCore.centered_id

#print axioms SelfNormalized.EmpiricalReservoir.PopulationCore.population_covariance_core
