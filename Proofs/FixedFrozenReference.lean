import FixedFrozenWord
import FixedGaussianBudget
import MixedWickFace
import EdgePolynomialDensity
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.FixedDimension
open Specification Experiments CutProjection RowCoefficient OperatorCylinder ProjectionDisk GaussianSymbols
open ProjectedSandwich ShiftedInversion

def fixedFrozenTerms {p} (P:RowLaw p) (n:ℕ) : Terms p :=
  (1,[])::termScale (Real.sqrt n)⁻¹ (edgeJet P 2 1)

def frozenInverse {p} (A:Matrix (Fin p) (Fin p) ℝ):=A.transpose*(A*A.transpose)⁻¹

def frozenReference {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (n:ℕ) (t:Vec p):Vec p→ℝ:=
  canonicalDensity (frozenInverse A) (1:Vec p) t (fixedFrozenTerms P n)

private theorem scale_action {p} (r:ℝ) (T:Terms p) (E:List (Slot p)→ℝ):
    ((termScale r T).map (fun v=>v.1*E v.2)).sum=r*(T.map (fun v=>v.1*E v.2)).sum := by
  induction T with
  | nil=>simp [termScale]
  | cons a t ih=>
    change r*a.1*E a.2+((termScale r t).map (fun v=>v.1*E v.2)).sum=r*(a.1*E a.2+(t.map (fun v=>v.1*E v.2)).sum)
    rw [ih,mul_add,mul_assoc]

private theorem scale_symbol {p} (A:Matrix (Fin p) (Fin p) ℝ) (s t:Vec p) (r:ℝ) (T:Terms p) (z:Plane p):
    orthantJetSymbol A s t (termScale r T) z=(r:ℂ)*orthantJetSymbol A s t T z :=by
  induction T with
  | nil=>simp [termScale,orthantJetSymbol]
  | cons a l ih=>
    change ((r*a.1:ℝ):ℂ)*_+orthantJetSymbol A s t (termScale r l) z=(r:ℂ)*((a.1:ℂ)*_+orthantJetSymbol A s t l z)
    rw [ih,Complex.ofReal_mul];ring

theorem frozen_symbol {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (n:ℕ) (t:Vec p) (z:Plane p)
    (std:standardRows P) {q M:ℝ} (q3:3≤q) (mom:momentBound P q M):
    orthantJetSymbol A (1:Vec p) t (fixedFrozenTerms P n) z=
      symbolGen A z*(1+((Real.sqrt n)⁻¹:ℝ)*firstTerm P Finset.univ t z) :=by
  change (1:ℂ)*cWord _ [] 0+orthantJetSymbol A 1 t (termScale (Real.sqrt n)⁻¹ (edgeJet P 2 1)) z=_
  rw [scale_symbol,first_symbol P A t z std q3 mom]
  simp [cWord,exactMark];ring

theorem frozen_inverse {p} (A:Matrix (Fin p) (Fin p) ℝ) (inv:(A*A.transpose)⁻¹*(A*A.transpose)=1):
    frozenInverse A * A=1 ∧ A*frozenInverse A=1 :=by
  have h:A*frozenInverse A=1:=by rw [frozenInverse,←Matrix.mul_assoc];exact Matrix.mul_eq_one_comm.mp inv
  exact ⟨Matrix.mul_eq_one_comm.mp h,h⟩

theorem eventMeas {p} (str:Fin p→Bool) (t:Vec p):MeasurableSet (event str t):=by
  simp only [event,setOf_forall]
  apply MeasurableSet.iInter;intro j;cases h:str j
  · exact measurableSet_le measurable_const (measurable_pi_apply j)
  · exact measurableSet_lt measurable_const (measurable_pi_apply j)

theorem frozen_reference_facts {p} (P:RowLaw p) (A:Matrix (Fin p) (Fin p) ℝ) (n:ℕ) (t:Vec p)
    {q M κ K:ℝ} (q3:3≤q) (kp:0<κ) (Kp:0<K) (mom:momentBound P q M) (std:standardRows P)
    (sp:spectralBounds P κ K) (fac:∀i j,(∑l,A i l*A j l)=correl P i j) :
    let g:=frozenReference P A n t
    Measurable g ∧ MemLp g 2 (factorLaw A) ∧
    (∀a ξ:Vec p, let z:=contour a ξ
      transform (factorLaw A) g id a ξ = Complex.exp (refQuad P Finset.univ z)*
        (1+((Real.sqrt n)⁻¹:ℝ)*firstTerm P Finset.univ t z)) ∧
    ∀str:Fin p→Bool,(∫y in event str t,g y ∂factorLaw A)=expansion P A (event str t) 2 n :=by
  intro g
  have gram:A*A.transpose=correl P:=by ext i j;exact fac i j
  obtain ⟨inv,_,lo,_,_⟩:=GrowingGaussian.population_precision P A kp Kp std sp fac
  obtain ⟨ba,ab⟩:=frozen_inverse A inv
  have facts:=canonical_regular A (frozenInverse A) ba (1:Vec p) t (fixedFrozenTerms P n)
  refine ⟨facts.1,facts.2,?_,?_⟩
  · intro a ξ z
    rw [show transform (factorLaw A) g id a ξ=orthantJetSymbol A 1 t (fixedFrozenTerms P n) z from canonical_transform _ _ ba ab _ _ _ _ _,
      frozen_symbol P A n t z std q3 mom]
    congr 1;exact gram_symbol _ _ gram z
  · intro str
    let B:=faceSet Finset.univ (1:Vec p) t
    have bd:MeasurableSet B:=by
      simp only [B,faceSet,Set.setOf_forall];exact (isClosed_iInter fun i=>isClosed_iInter fun _=>isClosed_le continuous_const (continuous_const.mul (continuous_apply i))).measurableSet
    have ev:=eventMeas str t
    have diag (i:Fin p):(A*A.transpose) i i=1:= (fac i i).trans (std i).2
    have zero:gaussianBoundary A B 0=gaussianBoundary A (event str t) 0:=by
      rw [←factorLaw_boundary _ _ bd,←factorLaw_boundary _ _ ev]
      simpa only [setIntegral_const,smul_eq_mul,mul_one] using (mixed_factor_integral A diag str t (fun _=>1)).symm
    obtain ⟨poly,_,_,rep⟩:=edgeworth_coefficient_polynomial_density P A kp Kp std sp fac 2 1
    have one:signedCoefficient P A B 2 1=signedCoefficient P A (event str t) 2 1:=
      (rep B bd).trans ((mixed_factor_integral A diag str t _).symm.trans (rep _ ev).symm)
    rw [expansion_two_terms,←zero,←one]
    have w:=canonical_mixed_orthant A (frozenInverse A) (A*A.transpose)⁻¹ ba ab diag inv (inv_pos.mpr Kp) lo str t (fixedFrozenTerms P n)
    apply w.trans
    change (1:ℝ)*evalWord (gaussianBoundary A B) [] 0+_=_
    rw [one_mul,evalWord];apply congrArg (_+·)
    exact scale_action _ _ (fun w=>evalWord (gaussianBoundary A B) w 0)

end SelfNormalized.FixedDimension
