import SelfNormalized.Section836Extract
import SelfNormalized.Section836Atoms
open Real MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal ComplexOrder
noncomputable section
set_option maxHeartbeats 3500000
namespace WildOrthantGeometry
variable {k : ℕ}
def orthant (d : Vec k) : Set (Vec k) := {z | ∀ i, d i ≤ z i}
theorem orthant_meas (d : Vec k) : MeasurableSet (orthant d) := by
  have h : orthant d = ⋂ i, {z : Vec k | d i ≤ z i} := by ext z; simp [orthant]
  rw [h]; exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
def gaussianOrthantMass (H : Fin k→Fin k→ℝ) (t : Vec k) : ℝ :=
  (∫ y in orthant t, exp (-(bil H y y)/2)) / ∫ y : Vec k, exp (-(bil H y y)/2)

end WildOrthantGeometry
namespace OrdinaryWildThreeHalves
open WildOrthantGeometry (bil)
def stdGaussian : ProbabilityMeasure ℝ:=⟨gaussianReal 0 1,inferInstance⟩
theorem product_density {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ]
    (f:Ω→ℝ) (_fm:Measurable f) (fi:Integrable f μ) (fn:∀x,0≤f x)
    [IsProbabilityMeasure (μ.withDensity (fun x=>ENNReal.ofReal (f x)))] (m:ℕ) :
    Measure.pi (fun _ : Fin m=>μ.withDensity (fun x=>ENNReal.ofReal (f x)))=
      (Measure.pi (fun _ : Fin m=>μ)).withDensity (fun x=>ENNReal.ofReal (∏ i,f (x i))) := by
  classical
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  let ms := fun i : Fin m => (⟨μ.restrict (s i)⟩:MeasureSpace Ω)
  have ip : Integrable (fun x:Fin m→Ω=>∏ i,f (x i)) (Measure.pi fun i=>μ.restrict (s i)) :=
    @Integrable.fintype_prod_dep ℝ _ (Fin m) _ (fun _=>Ω) (fun _=>f) ms
      (fun i=>inferInstanceAs (SigmaFinite (μ.restrict (s i)))) fun _=>fi.integrableOn
  have eqp := @integral_fintype_prod_eq_prod ℝ _ (Fin m) _ (fun _=>Ω) (fun _=>f) ms
      (fun i=>inferInstanceAs (SigmaFinite (μ.restrict (s i))))
  change (∫ x,∏ i,f (x i) ∂(Measure.pi fun i=>μ.restrict (s i)))=∏ i,∫ x in s i,f x ∂μ at eqp
  rw [←ofReal_integral_eq_lintegral_ofReal ip (ae_of_all _ fun x=>Finset.prod_nonneg fun i _=>fn (x i)),eqp,
    ENNReal.ofReal_prod_of_nonneg (fun i _=>integral_nonneg (fun x=>fn x))]
  apply Finset.prod_congr rfl;intro i _
  rw [withDensity_apply _ (hs i),←ofReal_integral_eq_lintegral_ofReal fi.restrict (ae_of_all _ fn)]

theorem sample_gaussian_integral {n:ℕ} (f:Vec n→ℝ) :
    (∫ w, f w ∂sample stdGaussian n) =
      (sqrt (2*π))⁻¹^n * ∫ w, exp (-energy w/2)*f w := by
  let d := gaussianPDFReal 0 1
  have dens : (volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (d x))=gaussianReal 0 1 := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero]; rfl
  haveI : IsProbabilityMeasure ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal (d x))) :=
    dens.symm ▸ inferInstanceAs (IsProbabilityMeasure (gaussianReal 0 1))
  have fm : Measurable d := by dsimp only [d,gaussianPDFReal_def]; fun_prop
  have fn (x) : 0≤d x := gaussianPDFReal_nonneg _ _ _
  have nd := product_density volume d fm (integrable_gaussianPDFReal 0 1) fn n
  simp only [dens] at nd
  have rm : Measurable (fun w:Vec n => ∏ i, d (w i)) :=
    Finset.measurable_prod _ fun i _=>fm.comp (measurable_pi_apply i)
  change (∫ w, f w ∂Measure.pi (fun _:Fin n=>gaussianReal 0 1))=_
  rw [nd,integral_withDensity_eq_integral_toReal_smul rm.ennreal_ofReal (ae_of_all _ fun _=>ENNReal.ofReal_lt_top)]
  have value (w:Vec n) : (∏i,d (w i))=(sqrt (2*π))⁻¹^n*exp (-energy w/2) := by
    simp only [d,gaussianPDFReal_def,NNReal.coe_one,mul_one,sub_zero,prod_mul_distrib,
      prod_const,card_univ,Fintype.card_fin,←Real.exp_sum,energy,←Finset.sum_neg_distrib,←sum_div]
  simp only [ENNReal.toReal_ofReal (prod_nonneg (fun i _=>fn _)),smul_eq_mul,value,mul_assoc]
  simp only [ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg (inv_nonneg.mpr (sqrt_nonneg (2*π))) n) (exp_nonneg _)),mul_assoc]
  change (∫ w:Vec n, (sqrt (2*π))⁻¹^n*(exp (-energy w/2)*f w))=_
  rw [integral_const_mul]
def coreIndex {p:ℕ} (J:Finset (Fin p)):Fin J.card→Fin p:=J.orderEmbOfFin rfl

theorem block_positive {k p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (kp:0<κ) (J:Fin k ↪ Fin p) :
    (blockPopulation P J).PosDef := by
  let R := blockPopulation P J
  have rs(i j) : R i j=R j i := by
    apply integral_congr_ae; exact ae_of_all _ fun x=>mul_comm (x (J i)) (x (J j))
  have e(z) := population_block_spectrum P data J z
  have pd : R.PosDef := by
    constructor
    · apply Matrix.IsHermitian.ext; intro i j; simpa using rs j i
    · intro z zn
      have ex : ∃i,z i≠0 := by
        classical
        apply Classical.byContradiction; intro neg
        apply zn; funext i; exact not_ne_iff.mp (fun h=>neg ⟨i,h⟩)
      obtain ⟨i,hi⟩:=ex
      have pos : 0<energy z := (sq_pos_of_ne_zero hi).trans_le (Finset.single_le_sum (s:=univ)
        (f:=fun i=>(z i)^2) (fun j _=>sq_nonneg _) (mem_univ i))
      have lower := (mul_pos kp pos).trans_le (e z).1
      simpa only [star_trivial,bil,Matrix.mulVec,dotProduct,mul_sum] using lower

  exact pd
end OrdinaryWildThreeHalves
end
noncomputable section
set_option maxHeartbeats 4500000
section
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)

theorem measurable_factor {k p:ℕ} (A:Matrix (Fin k) (Fin p) ℝ):Measurable A.mulVec:=by
  unfold Matrix.mulVec dotProduct;fun_prop

private theorem dot_self_zero {k:ℕ} {v:Vec k} (h:dotProduct v v=0):v=0:=by
  funext i
  have z:(v i)^2≤∑j,(v j)^2:=Finset.single_le_sum (s:=univ) (f:=fun j=>(v j)^2) (fun _ _=>sq_nonneg _) (mem_univ _)
  simp only [sq,dotProduct] at z h
  change v i=0
  nlinarith only [z,h]

/-- Equality of the distributions of rectangular Gaussian factors with the
same Gram matrix. The two ambient dimensions may differ. -/
theorem factor_law_eq_of_gram {k p q:ℕ} (A:Matrix (Fin k) (Fin p) ℝ) (B:Matrix (Fin k) (Fin q) ℝ)
    (same:A*A.transpose=B*B.transpose):
    (standardArray p).map A.mulVec=(standardArray q).map B.mulVec:=by
  let L:Vec k→ₗ[ℝ] Vec k→ₗ[ℝ] ℝ:=LinearMap.mk₂ ℝ dotProduct add_dotProduct smul_dotProduct dotProduct_add dotProduct_smul
  have ld(v w:Vec k):L v w=dotProduct v w:=rfl
  have lc:Continuous (fun vw:Vec k×Vec k=>L vw.1 vw.2):=by simp only [ld,dotProduct];fun_prop
  have inj(v:Vec k)(nv:v≠0):L v≠0:=by
    intro h
    have z:=congrArg (fun f:Vec k→ₗ[ℝ] ℝ=>f v) h
    change L v v=0 at z;rw [ld] at z;exact nv (dot_self_zero z)
  letI {l:ℕ}:IsProbabilityMeasure (standardArray l):=Measure.pi.instIsProbabilityMeasure _
  letI {l:ℕ} (C:Matrix (Fin k) (Fin l) ℝ):IsProbabilityMeasure ((standardArray l).map C.mulVec):=
    isProbabilityMeasure_map (measurable_factor C).aemeasurable
  apply ext_of_integral_char_eq Real.continuous_probChar Real.probChar_ne_one inj lc
  intro w
  have phi {l:ℕ} (C:Matrix (Fin k) (Fin l) ℝ):
      (∫v,((BoundedContinuousFunction.char Real.continuous_probChar lc w) v:ℂ) ∂(standardArray l).map C.mulVec)=
      (exp (-dotProduct w ((C*C.transpose).mulVec w)/2):ℂ):=by
    rw [integral_map (measurable_factor C).aemeasurable (BoundedContinuousFunction.continuous _).measurable.aestronglyMeasurable]
    have h(v:Vec l): L (C.mulVec v) w=dotProduct (C.transpose.mulVec w) v:=by
      rw [ld,dotProduct_comm,Matrix.dotProduct_mulVec,Matrix.mulVec_transpose]
    have r:dotProduct (C.transpose.mulVec w) (C.transpose.mulVec w)=dotProduct w ((C*C.transpose).mulVec w):=by
      calc
        _ = dotProduct (Matrix.vecMul w C) (C.transpose.mulVec w):=by simp only [Matrix.mulVec_transpose]
        _ = dotProduct w (C.mulVec (C.transpose.mulVec w)):=(Matrix.dotProduct_mulVec ..).symm
        _ = _:=by rw [Matrix.mulVec_mulVec]
    have g:=WildCountSupport.ShiftedInversion.gaussian_kernel_fourier (C.transpose.mulVec w)
    change (∫v,Complex.exp ((L (C.mulVec v) w:ℂ)*Complex.I) ∂standardArray l)=_
    simp_rw [h]
    rw [←r];exact g
  rw [phi A,phi B,same]
end OrdinaryWildThreeHalves
end


section
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves
open WildCountSupport.PopulationAssembly (standardArray)
open WildOrthantGeometry (bil orthant gaussianOrthantMass)
theorem standard_row_integral {n:ℕ} (f:Vec n→ℝ) :
    (∫ w, f w ∂sample stdGaussian n) =
      (sqrt (2*π))⁻¹^n * ∫ w, exp (-energy w/2)*f w := sample_gaussian_integral f

/-- Exact change of variables from independent normal coordinates to a square
factor with precision H. The density constant cancels in probabilities. -/
theorem square_factor_integral {k:ℕ} (A H:Matrix (Fin k) (Fin k) ℝ) (det:A.det≠0)
    (identity:A.transpose*H*A=1) (f:Vec k→ℝ) (fm:Measurable f):
    (∫z,f (A.mulVec z) ∂standardArray k)=
     ((sqrt (2*π))⁻¹^k*|A.det⁻¹|)*(∫y,exp (-bil H y y/2)*f y):=by
  let W:=fun y:Vec k=>exp (-bil H y y/2)*f y
  have wm:Measurable W:=by dsimp only [W,bil];fun_prop
  have id(z:Vec k):bil H (A.mulVec z) (A.mulVec z)=energy z:=by
    have b(v:Vec k):bil H v v=dotProduct v (H.mulVec v):=by
      simp [bil,dotProduct,Matrix.mulVec,Finset.mul_sum]
    rw [b,dotProduct_comm,Matrix.dotProduct_mulVec]
    have a:=Matrix.mulVec_transpose A (H.mulVec (A.mulVec z))
    rw [←a,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,identity,Matrix.one_mulVec]
    simp only [dotProduct,energy,sq]
  have mapped: (volume:Measure (Vec k)).map A.mulVec=ENNReal.ofReal |A.det⁻¹| • volume:=
    Real.map_matrix_volume_pi_eq_smul_volume_pi det
  have cv:=integral_map (μ:=(volume:Measure (Vec k))) (measurable_factor A).aemeasurable wm.aestronglyMeasurable
  rw [mapped,integral_smul_measure,ENNReal.toReal_ofReal (abs_nonneg _),smul_eq_mul] at cv
  change (∫z,f (A.mulVec z) ∂sample stdGaussian k)=_
  rw [standard_row_integral]
  calc
    _ = (sqrt (2*π))⁻¹^k*(∫w,W (A.mulVec w)):=by simp only [W,id]
    _ = _:=by rw [←cv];ring

theorem square_factor_orthant {k:ℕ} (A H:Matrix (Fin k) (Fin k) ℝ) (det:A.det≠0)
    (identity:A.transpose*H*A=1) (t:Vec k):
    ((standardArray k).map A.mulVec).real (orthant t)=gaussianOrthantMass H t:=by
  let μ:Measure (Vec k):=(standardArray k).map A.mulVec
  letI : IsProbabilityMeasure (standardArray k):=Measure.pi.instIsProbabilityMeasure _
  letI : IsProbabilityMeasure μ:=isProbabilityMeasure_map (measurable_factor A).aemeasurable
  let Q:=fun y:Vec k=>exp (-bil H y y/2)
  let c:=(sqrt (2*π))⁻¹^k*|A.det⁻¹|
  have one:=square_factor_integral A H det identity (fun _=>1) measurable_const
  change (∫z:Vec k,(1:ℝ) ∂standardArray k)=c*∫y,Q y*1 at one
  simp only [mul_one,integral_const,measureReal_univ_eq_one,one_smul] at one
  let E:=orthant t
  have em:MeasurableSet E:=WildOrthantGeometry.orthant_meas t
  let f:Vec k→ℝ:=E.indicator (fun _=>1)
  have fm:Measurable f:=measurable_const.indicator em
  have h:=square_factor_integral A H det identity f fm
  have m:=integral_map (μ:=standardArray k) (measurable_factor A).aemeasurable fm.aestronglyMeasurable
  rw [←m] at h
  change (∫z,E.indicator (fun _=>(1:ℝ)) z ∂μ)=c*(∫y,Q y*f y) at h
  rw [integral_indicator_const _ em,smul_eq_mul,mul_one] at h
  have ind(y):Q y*f y=E.indicator Q y:=by by_cases mem:y∈E <;> simp [f,mem]
  simp_rw [ind] at h
  rw [integral_indicator em] at h
  change μ.real E=(∫y in E,Q y)/(∫y,Q y)
  have nz:(∫y,Q y)≠0:=by intro z;rw [z,mul_zero] at one;norm_num at one
  apply (eq_div_iff nz).mpr
  rw [h];linear_combination -(∫y in E,Q y)*one
end OrdinaryWildThreeHalves
end


section
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves
open WildCountSupport.PopulationAssembly (standardArray correlatedObservation)
open WildOrthantGeometry (bil orthant gaussianOrthantMass)

/-- The normalized precision integral is the actual probability for any
rectangular standard Gaussian factor whose row covariance is positive definite. -/
theorem gaussian_factor_precision {k p:ℕ} (A:Matrix (Fin k) (Fin p) ℝ)
    (R:Matrix (Fin k) (Fin k) ℝ) (fac:A*A.transpose=R) (pd:R.PosDef) (t:Vec k):
    ((standardArray p).map A.mulVec).real (orthant t)=gaussianOrthantMass (R⁻¹ : Matrix (Fin k) (Fin k) ℝ) t:=by
  let S:=pd.posSemidef.sqrt
  have sy:S.transpose=S:=pd.posSemidef.posSemidef_sqrt.1
  have ss:S*S=R:=pd.posSemidef.sqrt_mul_self
  have su:S.det≠0:=by
    intro z
    have d:=congrArg Matrix.det ss
    rw [Matrix.det_mul,z,zero_mul] at d
    exact pd.det_pos.ne' d.symm
  have si:S.transpose*R⁻¹*S=1:=by
    rw [sy,←ss,Matrix.mul_inv_rev,Matrix.mul_nonsing_inv_cancel_left _ _ su.isUnit,
        Matrix.nonsing_inv_mul _ su.isUnit]
  rw [factor_law_eq_of_gram A S (by rw [sy,ss,fac])]
  exact square_factor_orthant S R⁻¹ su si t

/-- Identifies the precision integral in the relative Fourier bound with the
same Gaussian intersection probability that is summed at central levels.
The strict and closed boundary conventions agree, including for the empty set. -/
theorem population_intersection_precision {p:ℕ} (P:ProbabilityMeasure (Vec p))
    {M κ K:ℝ} (data:dataClass P M κ K) (kp:0<κ) (_Kp:0<K)
    (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (J:Finset (Fin p)) (s:ℝ):
    upperIntersection A J s=gaussianOrthantMass ((blockPopulation P (coreIndex J))⁻¹ : Matrix (Fin J.card) (Fin J.card) ℝ) (fun _=>s):=by
  let e:Fin J.card ↪ Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  let B:Matrix (Fin J.card) (Fin p) ℝ:=fun j l=>A (e j) l
  let R:=blockPopulation P e
  let μ:=standardArray p
  let X:=correlatedObservation A
  let E:=orthant (fun _:Fin J.card=>s)
  have bm:Measurable B.mulVec:=measurable_factor B
  have xm(j:Fin p):Measurable (fun z=>X z j):=by dsimp only [X,correlatedObservation];fun_prop
  have m(j:Fin p):μ.map (fun z=>X z j)=gaussianReal 0 1:=by
    have d(i:Fin p):(A*A.transpose) i i=1:=(fac i i).trans ((gaussian_class_from_data P data).1 i).2
    have q:=WildCountSupport.ProjectedSandwich.factorLaw_marginal A d j
    rw [WildCountSupport.ProjectedSandwich.factorLaw,Measure.map_map (measurable_pi_apply _) (measurable_factor A)] at q
    exact q
  have atom(j:Fin p):∀ᵐ z ∂μ,X z j≠s:=by
    have zp:=Measure.map_apply (μ:=μ) (xm j) (measurableSet_singleton s)
    have null:(gaussianReal 0 1) {s}=0:=gaussianReal_absolutelyContinuous 0 one_ne_zero (measure_singleton s)
    rw [m j,null] at zp
    apply ae_iff.mpr
    simpa only [not_not,Set.preimage,Set.mem_singleton_iff] using zp.symm
  have cont:∀ᵐ z ∂μ,∀ j,X z j≠s:=ae_all_iff.mpr atom
  have hE:exceed X J s=ᵐ[μ] B.mulVec ⁻¹' E:=by
    filter_upwards [cont] with z hz
    apply propext
    change (∀j∈J,s<X z j) ↔ (∀l:Fin J.card,s≤X z (e l))
    constructor
    · exact fun h l=>(h _ (J.orderEmbOfFin_mem rfl l)).le
    · intro h j hj
      have mj:j∈Set.range (J.orderEmbOfFin rfl):=by rwa [J.range_orderEmbOfFin rfl]
      obtain ⟨l,rfl⟩:=mj
      exact lt_of_le_of_ne (h l) (hz _).symm
  have eR:B*B.transpose=R:=by ext j l;exact fac (e j) (e l)
  have pd:R.PosDef:=block_positive P data kp e
  calc
    upperIntersection A J s=μ.real (B.mulVec ⁻¹' E):=measureReal_congr hE
    _ =(μ.map B.mulVec).real E:=(map_measureReal_apply bm (WildOrthantGeometry.orthant_meas _)).symm
    _ = _:=gaussian_factor_precision B R eR pd _
end OrdinaryWildThreeHalves
end

#print axioms OrdinaryWildThreeHalves.population_intersection_precision
end
