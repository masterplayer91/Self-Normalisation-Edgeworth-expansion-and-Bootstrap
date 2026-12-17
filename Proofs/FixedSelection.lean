import FixedAllRectangles
import ExplicitPopulation
namespace SelfNormalized.FixedRectangle
noncomputable section
open Specification Experiments MeasureTheory PopulationAssembly CutProjection RowCoefficient Set Finset
open ProjectedSandwich FaceDeletion

/-- Each product of unrestricted coordinates and nonnegative signed half-lines
has one oriented-coordinate representation, without duplicating a coordinate. -/
theorem orthant_representation {p} (I:Fin p→Set ℝ) (h:∀i,simple (I i)):
   ∃(k:ℕ)(e:Fin k↪Fin p)(sg:Fin k→ℝ)(s:Fin k→Bool)(t:Vec k),
     (∀i,sg i*sg i=1) ∧ (∀i,0≤t i) ∧ box I=selectOriented e sg ⁻¹' event s t:=by
  classical
  let J:=Finset.univ.filter (fun i=>I i≠Set.univ)
  let e:Fin J.card↪Fin p:=(J.orderEmbOfFin rfl).toEmbedding
  have er:range (e:Fin J.card→Fin p)=↑J:=Finset.range_orderEmbOfFin J rfl
  have mem(i):e i∈J:=by change e i∈(J:Set (Fin p));rw [←er];exact mem_range_self i
  have faced(i):∃b s t,0≤t ∧ I (e i)=tail b s t:=(h _).resolve_left (Finset.mem_filter.mp (mem i)).2
  choose b strict t ht eq using faced
  let sg:Vec J.card:=fun j=>if b j then -1 else 1
  have signs(i):sg i*sg i=1:=by cases h:b i <;>norm_num [sg,h]
  have acts(i)(x:ℝ):sg i*x=signed (b i) x:=by cases h:b i <;>simp [sg,signed,h]
  refine ⟨_,e,sg,strict,t,signs,ht,?_⟩
  ext x
  change (∀i,x i∈I i) ↔ ∀j,WildFourier.face (strict j) (t j) (sg j*x (e j))
  calc _ ↔ ∀j,x (e j)∈I (e j):=by
             constructor
             · intro o j;exact o _
             · intro o j;by_cases jac:I j=Set.univ
               · simp [jac]
               · have m:j∈J:=Finset.mem_filter.mpr ⟨Finset.mem_univ _,jac⟩
                 change j∈(J:Set _) at m;rw [←er] at m
                 obtain ⟨u,rfl⟩:=m;exact o u
       _ ↔ _ := forall_congr' (fun j=>by rw [eq j,acts];rfl)

/-- A fixed-p orthant error transfers to the original population expansion
on all Borel hyper-rectangles, including unbounded ones. -/
theorem sampling_rectangles {p n s} (P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    {κ K E:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (h:∀(k:ℕ)(e:Fin k↪Fin p)(sg:Vec k)(str:Fin k→Bool)(t:Vec k),
       (∀j,sg j*sg j=1)→(∀j,0≤t j)→let S:=selectOriented e sg ⁻¹' event str t
       |rectangleMass P n S-expansion P A S s n|≤E)
    (S:Set (Vec p))(rs:isRectangle S):|rectangleMass P n S-expansion P A S s n|≤5^p*E:=by
  obtain ⟨U,V,iU,iV,signedE⟩:=OperatorCylinder.actual_expansion_finite_signed P A kp Kp sp fac s n
  letI:=iU
  letI:=iV
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let law:=rowArray n P
  letI:IsProbabilityMeasure law:=Measure.pi.instIsProbabilityMeasure _
  let f:Rows n p→Vec p:=fun x j=>component x j
  have mf:Measurable f:=by dsimp [f,component,columnNorm];fun_prop
  let X:=law.map f
  letI:IsFiniteMeasure X:=Measure.isFiniteMeasure_map law f
  have eq (B:Set (Vec p))(mB:MeasurableSet B):
      (X+V).real B-U.real B=rectangleMass P n B-expansion P A B s n:=by
    rw [measureReal_add_apply,signedE _ mB,show X.real B=rectangleMass P n B from map_measureReal_apply mf mB];ring
  rw [←eq _ (rectangleMeas rs)]
  apply rectangles_of_positive_orthants _ _ _ S rs
  intro I sides
  have mi(i):MeasurableSet (I i):=by
    rcases sides i with a|⟨b,s,t,_,a⟩
    · rw [a];exact MeasurableSet.univ
    · rw [a];exact mtail b s t
  have mB:MeasurableSet (box I):=by unfold box;rw [Set.setOf_forall];exact MeasurableSet.iInter fun i=>(measurable_pi_apply i) (mi i)
  obtain ⟨k,e,sg,str,t,sgn,pos,r⟩:=orthant_representation I sides
  rw [eq _ mB,r];exact h _ _ _ _ _ sgn pos
end
end SelfNormalized.FixedRectangle
