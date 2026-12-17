import SignedNativeLaw
import CriticalMarks
open MeasureTheory ProbabilityTheory Real Complex Finset Set
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion OperatorCylinder Specification FixedDimension ProjectionDisk CutProjection RowCoefficient Experiments
open ProjectedSandwich (factorLaw event)
attribute [local instance] OperatorCylinder.slotLawful
-- Only translation words are required for a linear normalized sum.
def meanTerms {k:ℕ}(P:RowLaw k)(n:ℕ):Terms k:=
  (1,[])::cubicAtoms (fun v:Fin k×Fin k×Fin k=>(sqrt (n:ℝ))⁻¹*third P v.1 v.2.1 v.2.2/6)
     (fun v=>[.inl v.1,.inl v.2.1,.inl v.2.2])

theorem atom_sum {p}{ι:Type*}[Fintype ι]{R:Type*}[AddCommMonoid R](c:ι→ℝ)(w:ι→List (Slot p))(f:ℝ×List (Slot p)→R):
    ((cubicAtoms c w).map f).sum=∑i,f (c i,w i):=by
  change ((Finset.univ.toList.map (fun i=>(c i,w i))).map f).sum=_
  simp only [List.map_map,Finset.sum_map_toList,Function.comp_apply]

theorem pure_cubic_symbol {k:ℕ}(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ)(n:ℕ)(t:V k)(z:Plane k):
    orthantJetSymbol A (1:V k) t (meanTerms P n) z=
      symbolGen A z*(1+((sqrt (n:ℝ))⁻¹:ℝ)*firstTerm P univ 0 z):=by
  let c:=fun j=>(t j:ℂ)*z j
  let W:=fun w:List (Slot k)=>cWord (fun v=>Complex.exp (∑i,z i*(v (.inl i):ℂ))*exactMark c (fun i=>(v (.inr i):ℂ))*symbolGen A z) w 0
  have nil:W []=symbolGen A z:=by dsimp [W,cWord,exactMark];simp
  have three(i j l:Fin k):W [.inl i,.inl j,.inl l]=symbolGen A z*(z i*z j*z l):=by
    rw [show W [.inl i,.inl j,.inl l]=_ from affine_cubic_word A c z _ (by intro a;simp [List.count_cons,beq_iff_eq])]
    simp [mul_assoc]
  unfold meanTerms orthantJetSymbol
  simp only [List.map_cons,List.sum_cons,atom_sum,Fintype.sum_prod_type,Pi.one_apply,one_mul]
  change (1:ℂ)*W []+(∑i,∑j,∑l,(((sqrt (n:ℝ))⁻¹*third P i j l/6:ℝ):ℂ)*W [.inl i,.inl j,.inl l])=_
  simp_rw [nil,three]
  simp only [firstTerm,Pi.zero_apply,ofReal_zero,mul_zero,zero_mul,sum_const_zero,zero_div,sub_zero]
  simp only [Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat,div_eq_mul_inv,one_mul,
    mul_add,mul_one,Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro l _;push_cast;ring

theorem mean_density_mass {k:ℕ}(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ)(n:ℕ)(t:V k)
    {q M κ K:ℝ}(q3:3≤q)(kp:0<κ)(Kp:0<K)(mom:momentBound P q M)(std:standardRows P)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)(E:Set (V k))(em:MeasurableSet E):
    (∫x in E,frozenReference P A n 0 x ∂factorLaw A)=
    ∫x in E,canonicalDensity (frozenInverse A) (1:V k) t (meanTerms P n) x ∂factorLaw A:=by
  obtain ⟨iv,_,_,_,_⟩:=GrowingGaussian.population_precision P A kp Kp std sp fac
  obtain ⟨ba,ab⟩:=frozen_inverse A iv
  have rf:=(frozen_reference_facts P A n 0 q3 kp Kp mom std sp fac)
  have rt:=canonical_regular A (frozenInverse A) ba (1:V k) t (meanTerms P n)
  apply SignedProjection.projected_mass_unique (factorLaw A) (factorLaw A) _ _ id id
    rf.1 rt.1 (rf.2.1.integrable (by norm_num)) (rt.2.integrable (by norm_num))
    measurable_id measurable_id _ E em
  intro u
  let z:=contour (0:V k) u
  have wave(x:V k):SignedProjection.wave u x=Complex.exp (complexPair z x):=by
    unfold SignedProjection.wave SignedProjection.pair complexPair z contour;congr 1
    simp only [Pi.zero_apply,Complex.ofReal_zero,zero_add,Complex.ofReal_sum,Complex.ofReal_mul,Finset.sum_mul]
    apply sum_congr rfl;intro i _;ring
  simp only [id_eq,wave]
  have f:=canonical_transform A (frozenInverse A) ba ab (1:V k) 0 (fixedFrozenTerms P n) (0:V k) u
  have g:=canonical_transform A (frozenInverse A) ba ab (1:V k) t (meanTerms P n) (0:V k) u
  rw [transform_as_laplace] at f g
  exact (f.trans (frozen_symbol P A n 0 z std q3 mom)).trans ((g.trans (pure_cubic_symbol P A n t z)).symm)

#print axioms mean_density_mass
end SelfNormalized.EmpiricalCube
