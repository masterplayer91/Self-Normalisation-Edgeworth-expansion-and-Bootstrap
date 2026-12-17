import ProjectionAction
import PopulationRare
import ExitSectors
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments OperatorCylinder MeasureTheory Real Finset
open RareGaussian CutProjection PopulationAssembly ExitSectors Filter Set Occupancy
open scoped BigOperators Matrix

theorem eventMeas {k} (u:Fin k→Bool)(t:Vec k):MeasurableSet (ProjectedSandwich.event u t):=by
  simp only [ProjectedSandwich.event,Set.setOf_forall];apply MeasurableSet.iInter;intro i
  cases h:u i with
  | false=>exact measurableSet_le measurable_const (measurable_pi_apply i)
  | true=>exact measurableSet_lt measurable_const (measurable_pi_apply i)

theorem zeroThirdLower {p k} (P:RowLaw p)(e:Fin k↪Fin p)(s:Vec k)
    (z:∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0):
    ∀i j l,(∫x:Vec k,x i*x j*x l ∂(lowerLaw P e s:Measure _))=0:=by
  intro i j l
  rw [mappedIntegral P e s (fun x=>x i*x j*x l) (by fun_prop)]
  have h (x:Vec p):selectOriented e s x i*selectOriented e s x j*selectOriented e s x l=
       (s i*s j*s l)*(x (e i)*x (e j)*x (e l)):=by dsimp [selectOriented];ring
  simp_rw [h,integral_const_mul,z,mul_zero]

theorem boundarySourceZero {p} (A:Matrix (Fin p) (Fin p) ℝ)(S:Set (Vec p)):
    gaussianBoundary A S 0=(standardArray p).real ((correlatedObservation A) ⁻¹' S):=by
  simp only [gaussianBoundary,Pi.zero_apply,add_zero,Real.sqrt_one,div_one,standardArray,correlatedObservation,measureReal_def];rfl

theorem actualJointEnvelope (s:ℕ)(ss:2≤s){q M κ K B:ℝ}
    (lo:(s+1:ℕ)≤q)(hi:q≤(s+2:ℕ))(hM:0≤M)(hk:0<κ)(hK:0<K)(hB:1≤B):
    ∃C:ℝ,0<C ∧ ∀ᶠ D:ℝ in atTop,∀{n p m k:ℕ}(P:RowLaw p)(A:Mat p)
        (I:Fin p→Set ℝ)(ends:∀j,Ends (I j))(J:Finset (Fin p))(U V:Measure (Vec p))
        [IsFiniteMeasure U] [IsFiniteMeasure V] {H:ℝ},
      0<n→0<p→1≤m→J.card=k→standardRows P→momentBound P q M→spectralBounds P κ K→
      (∀i j,(∑l,A i l*A j l)=correl P i j)→tailScale n p q≤exp (1-D)→
      ((wScale n p)^s≤exp (1-D) ∨ (s=2 ∧ ∀i j l,(∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0))→
      0≤H→(∀i,|(ends i).lo|≤H ∧ |(ends i).hi|≤H)→1+H≤B*D*sqrt (ell p)→
      (∀S,MeasurableSet S→U.real S-V.real S=testedQm P (D*paperX n p)⁻¹ n m A S)→
      |U.real {x|J⊆violations I x}-V.real {x|J⊆violations I x}|≤
      exp (C*m*log (exp 1*m*D)+C*m*log (1+(k:ℝ)))*(standardArray p).real {g|J⊆violations I (correlatedObservation A g)}:=by
  classical
  obtain ⟨C,cp,ev⟩:=population_rare_envelope s ss lo hi hM hk hK hB
  refine ⟨C,cp,?_⟩
  filter_upwards [ev] with D rare
  intro n p m k P A I ends J U V iu iv H hn hp hm card std moment spec fac tail regime H0 hEnds height signed
  let e:Fin k↪Fin p:=(J.orderEmbOfFin card).toEmbedding
  have r:Set.range (e:Fin k→Fin p)=↑J:=Finset.range_orderEmbOfFin J card
  let a:=exp (C*m*log (exp 1*m*D)+C*m*log (1+(k:ℝ)))
  let G:=correlatedObservation A
  have mg:Measurable G:=by change Measurable (fun g:Vec p=>fun j=>∑l,A j l*g l);fun_prop
  letI gprob:IsProbabilityMeasure (standardArray p):=Measure.pi.instIsProbabilityMeasure _
  let maskS:=choices ends (e:Fin k→Fin p)
  have estimate (z:Fin k→Bool):|U.real (maskS z)-V.real (maskS z)|≤a*(standardArray p).real (G ⁻¹' maskS z):=by
    let sg:Vec k:=fun i=>if z i then 1 else -1
    let u:Fin k→Bool:=fun i=>if z i then (ends (e i)).hiStrict else (ends (e i)).loStrict
    let t:Vec k:=fun i=>if z i then (ends (e i)).hi else -(ends (e i)).lo
    let S:=ProjectedSandwich.event u t
    have ms:MeasurableSet S:=eventMeas _ _
    have meq:maskS z=selectOriented e sg ⁻¹' S:=choices_oriented ends _ z
    have sign (i:Fin k):sg i*sg i=1:=by cases h:z i <;> norm_num [sg,h]
    obtain ⟨F,hF,hD⟩:=existsLowerFactor P A e sg fac
    let Q:=lowerLaw P e sg
    let R:Mat k:=correl Q
    have rfac:F*F.transpose=R:=by ext i j;exact hF i j
    have spec':=spectralLower P e sg sign spec
    have rs (i j:Fin k):R i j=R j i:=by simp [R,correl,mul_comm]
    have low (v:Vec k):κ*var v≤GaussianOrthant.bil R v v:=by
      simpa only [var,GaussianOrthant.bil,mul_assoc,R,Q] using (spec' v).1
    have high (v:Vec k):GaussianOrthant.bil R v v≤K*var v:=by
      simpa only [var,GaussianOrthant.bil,mul_assoc,R,Q] using (spec' v).2
    have regime':(wScale n p)^s≤exp (1-D) ∨ (s=2 ∧ ∀i j l,(∫x:Vec k,x i*x j*x l ∂(Q:Measure _))=0):=
      regime.imp_right fun h=>⟨h.1,zeroThirdLower _ _ _ h.2⟩
    have bounded (i:Fin k):|t i|≤H:=by cases h:z i <;> simp [t,h,hEnds]
    have result:=rare Q F R u t hn hp hm (standardLower P e sg sign std) (momentLower P e sg sign moment)
      tail regime' H0 bounded height rfac rs low high
    have base:=boundaryLower A F e sg hD S ms 0
    have v0:lowerParam e sg 0=0:=by funext i;simp [lowerParam]
    rw [v0,boundarySourceZero] at base
    rw [signed (maskS z) (choices_measurable ends e z),meq,testedQmLower _ _ _ _ _ sign hD _ _ _ _ ms]
    change _≤a*(standardArray p).real (correlatedObservation A ⁻¹' (selectOriented e sg ⁻¹' S));rw [base]
    exact result
  have Ue:=measure_splits U id measurable_id ends e J r
  have Ve:=measure_splits V id measurable_id ends e J r
  have Ge:=measure_splits (standardArray p) G mg ends e J r
  simp only [id_eq,Set.preimage_id_eq] at Ue Ve
  rw [Ue,Ve,←Finset.sum_sub_distrib,Ge]
  apply transfer;exact estimate

end SelfNormalized.RowCoefficient
