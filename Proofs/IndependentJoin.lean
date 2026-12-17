import IndependentAccumulation
import IndependentEndpoints
noncomputable section
namespace SelfNormalized.IndependentExpansion
open RectangleProduct Specification Experiments RowCoefficient GrowingGaussian ScalarEdgeworth
open MeasureTheory ProbabilityTheory Real TwoTermProducts Set AllRectangles OperatorCylinder
open scoped BigOperators

theorem halfToAllSigned {n p} (P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ){κ K ε:ℝ}
    (hk:0<κ)(hK:0<K)(sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (s:ℕ)(e0:0≤ε)(h:∀a b:Vec p,(∀j,a j≤b j)→
      |rectangleMass P n (halfBox a b)-expansion P A (halfBox a b) s n|≤ε)
    {B:Set (Vec p)}(rect:isRectangle B):|rectangleMass P n B-expansion P A B s n|≤ε:=by
  obtain ⟨U,V,iu,iv,rep⟩:=actual_expansion_finite_signed P A hk hK sp fac s n
  let T:Rows n p→Vec p:=fun x j=>component x j
  have mt:Measurable T:=by apply measurable_pi_lambda;intro j;dsimp [T,component,columnNorm];fun_prop
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let ν:Measure (Vec p):=(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).map T
  letI Ξ:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure ν:=isProbabilityMeasure_map mt.aemeasurable
  have eq (D:Set (Vec p))(mD:MeasurableSet D):
      (ν+V).real D-U.real D=rectangleMass P n D-expansion P A D s n:=by
    have hν:ν.real D=rectangleMass P n D:=by dsimp only [ν];rw [map_measureReal_apply mt mD];rfl
    rw [measureReal_add_apply,hν,rep D mD];ring
  have rhs {a b:Vec p}:|(ν+V).real (halfBox a b)-U.real (halfBox a b)|≤ε:=by
    by_cases ab:∀j,a j≤b j
    · exact (eq _ (MeasurableSet.univ_pi fun _=>measurableSet_Ioc)) ▸ h a b ab
    · push_neg at ab;obtain ⟨j,jh⟩:=ab
      have empty:halfBox a b=∅:=by
        apply Set.eq_empty_of_forall_not_mem
        intro x hx;have t: a j<x j ∧ x j≤b j:=(Set.mem_univ_pi.mp hx) j
        linarith
      simpa only [empty,measureReal_empty,sub_self,abs_zero] using e0
  rw [←eq B (GrowingGaussian.rect_measurable rect)]
  exact halfopen_to_all (ν+V) U (fun _ _=>rhs) rect

theorem iocExpansion {n p:ℕ}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P)
    {κ K q M:ℝ}(hk:0<κ)(hK:0<K)(hq:3≤q)(mom:momentBound P q M)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (a b:Vec p)(ab:∀j,a j≤b j):
    let g:=fun i=>gMass (Ioc (a i) (b i)) 0
    let c:=fun i=> (√(n:ℝ))⁻¹*(skewFace (∫t:ℝ,t^3 ∂μ i) (b i)-skewFace (∫t:ℝ,t^3 ∂μ i) (a i))
    expansion P A (halfBox a b) 2 n=(∏i,g i)+linear g c (List.ofFn id):=by
  intro g c
  let I:=fun i=>Ioc (a i) (b i)
  have mi (i):MeasurableSet (I i):=measurableSet_Ioc
  have gram:A*A.transpose=1:=by
    have cv:=(diagonalMoments P μ pop std).1
    ext i j;simpa [Matrix.mul_apply,Matrix.one_apply,Matrix.transpose_apply,cv] using fac i j
  change expansion P A (Set.univ.pi I) 2 n=_
  rw [explicitTwoTerms P A (Set.univ.pi I) n hk hK hq mom std sp fac (MeasurableSet.univ_pi mi)]
  have ref:gaussianBoundary A (Set.univ.pi I) 0=∏i,g i:=by
    simpa [g,I,shiftProbability,gaussianBoundary,halfBox] using shiftProduct A gram I mi 0
  rw [ref,add_right_inj,productLinear,productFirstCorrection P A μ pop std fac I mi,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  rw [←mul_assoc,show (∫t:ℝ,t^3 ∂μ j)*(-gd (I j) 3 0/3-gd (I j) 1 0/2)=_ from iocSkew _ _ _ (ab j)]
  rfl

/-- Reduction of the entire hyper-rectangle theorem to scalar CDF
approximations with dimension-wide floors. The target on the left is the
manuscript's differential operator, without a product surrogate. -/
theorem scalarIntervalsToLaw {n p:ℕ}(hp:0<p)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P)
    {κ K q M:ℝ}(hk:0<κ)(hK:0<K)(hq:3≤q)(mom:momentBound P q M)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    {v w:ℝ}(v0:0≤v)(v1:v≤1/2)(w0:0≤w)
    (scalar:∀(i:Fin p)(a b:ℝ),a≤b→
      let g:=gMass (Ioc a b) 0
      let c:=(√(n:ℝ))⁻¹*(skewFace (∫t:ℝ,t^3 ∂μ i) b-skewFace (∫t:ℝ,t^3 ∂μ i) a)
      let f:=scalarMass n (μ i) (Ioc a b)
      |f-g|≤v*(1-g+(p:ℝ)⁻¹) ∧ |f-g-c|≤w*(1-g+(p:ℝ)⁻¹)):
    ∀B:Set (Vec p),isRectangle B→|rectangleMass P n B-expansion P A B 2 n|≤16*exp 2*(w+v^2):=by
  intro B rb
  apply halfToAllSigned P A hk hK sp fac 2 (by positivity) _ rb
  intro a b ab
  let g:=fun i=>gMass (Ioc (a i) (b i)) 0
  let c:=fun i=>(√(n:ℝ))⁻¹*(skewFace (∫t:ℝ,t^3 ∂μ i) (b i)-skewFace (∫t:ℝ,t^3 ∂μ i) (a i))
  rw [iocExpansion P A μ pop std hk hK hq mom sp fac a b ab,←sub_sub]
  apply weightedOriginal hp P μ pop (fun i=>Ioc (a i) (b i)) (fun _=>measurableSet_Ioc) g c v0 v1 w0
  · intro i;exact ⟨ENNReal.toReal_nonneg,by
      have h:=measureReal_mono (μ:=gaussianReal 0 1) (Set.subset_univ (Ioc (a i) (b i)))
      simpa [gMass,g] using h⟩
  · exact fun i=>(scalar i (a i) (b i) (ab i)).1
  · exact fun i=>(scalar i (a i) (b i) (ab i)).2

end SelfNormalized.IndependentExpansion
