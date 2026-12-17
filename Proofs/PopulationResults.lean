import PopulationTheorems
import FourthBand
import TranslationCorrection
import EdgePolynomialDensity

/-!
# Uniform population Edgeworth remainders

The row law is the actual law of one standardized observation. Both the probability
of the self-normalized rectangle and the signed Edgeworth correction are evaluated on
that law. The positive constants are chosen before the sample and dimension. The
separate branches below show exactly which cutoff is used in the zero-skewness case.
-/
noncomputable section
namespace SelfNormalized.Manuscript
open Specification Experiments MeasureTheory Real Finset RowCoefficient PopulationAssembly
open scoped BigOperators Matrix

/-- Theorem 2.1, the displayed general-skewness bound, in supremum form. -/
theorem two_term {q M κ K b ρ:ℝ}(q3:3≤q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→
    twoTermError P A n≤C*((ell p)^3/n+tailScale n p q*(logCut (tailScale n p q+(ell p)^3/n))^(q+1)):=
  explicitGeneralOfSampling q3 q4 M0 kp Kp
    (PopulationTheorems.sampling (by decide) q3 (by simp) M0 kp Kp bp r0 r1)

/-- Theorem 2.1, all joint third moments zero. No cubic rate occurs, even in logCut. -/
theorem two_term_zero {q M κ K b ρ:ℝ}(q3:3≤q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→(∀i j l,RowCoefficient.third P i j l=0)→
    twoTermError P A n≤C*(tailScale n p q*(logCut (tailScale n p q))^(q+1)):=
  explicitZeroOfSampling q3 q4 M0 kp Kp
    (PopulationTheorems.sampling (by decide) q3 (fun _=>q4) M0 kp Kp bp r0 r1)

/-- Theorem 2.1, the fourth-moment exponential-band consequence for every beta>0. -/
theorem four_moments {M κ K b ρ β:ℝ}(M0:0≤M)(kp:0<κ)(Kp:0<K)
    (bp:0<b)(r0:0≤ρ)(r1:ρ<1)(bet:0<β):
    ∃ C Cstar:ℝ,0<C ∧ 0<Cstar ∧ ∀n p:ℕ,0<n→0<p→(n:ℝ)^β≤ell p→
    ∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
    standardRows P→momentBound P 4 M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
    projectedGap P ⌈Cstar*(1+log n)⌉₊ b ρ→twoTermError P A n≤C*((ell p)^3/n):=by
  obtain ⟨C,S,cp,sp,h⟩:=two_term (q:=4) (by norm_num) (by norm_num) M0 kp Kp bp r0 r1
  refine ⟨C*(1+(1+5/β)^5),S,by positivity,sp,?_⟩
  intro n p hn hp band P A std mom spec fac gap
  exact (h n p hn hp P A std mom spec fac gap).trans
    ((mul_le_mul_of_nonneg_left (fourthBand hn hp bet band) cp.le).trans_eq (mul_assoc ..).symm)

/-- Theorem 2.5, the displayed bound for every s>=2 and every positive n,p. -/
theorem higher_order (s:ℕ) (ss:2≤s) {δ M κ K b ρ:ℝ} (d0:0<δ)(d1:δ≤1)(M0:0≤M)
    (kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):HighOrderRemainder s δ M κ K b ρ :=
  PopulationTheorems.theorem_2_5 s ss d0.le d1 M0 kp Kp bp r0 r1

/-- Degree, integrability, simultaneous representation, parity and moment order,
for the same coefficient used by higher_order. -/
theorem coefficient_structure {p} (P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    {κ K:ℝ}(kp:0<κ)(Kp:0<K)(std:standardRows P)(sp:spectralBounds P κ K)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j)(s j:ℕ):
    (∃W:MvPolynomial (Fin p) ℝ,W.totalDegree≤3*j ∧
      Integrable (fun x=>MvPolynomial.eval x W) (ProjectedSandwich.factorLaw A) ∧
      ∀B:Set (Vec p),MeasurableSet B→signedCoefficient P A B s j=
        ∫x in B,MvPolynomial.eval x W ∂ProjectedSandwich.factorLaw A) ∧
    (∀B:Set (Vec p),signedCoefficient P A ((fun x:Vec p=> -x) ⁻¹' B) s j=
      (-1:ℝ)^j*signedCoefficient P A B s j) ∧
    (∀Q:RowLaw p,MomentJets.agreement (j+2) P Q→∀B:Set (Vec p),
      signedCoefficient P A B s j=signedCoefficient Q A B s j):=
  ⟨CutProjection.edgeworth_coefficient_polynomial_density P A kp Kp std sp fac s j,
   fun B=>CoefficientParity.signedCoefficient_reflection P A B s j,
   fun _ a B=>MomentJets.coefficient_eq a A B s⟩

end SelfNormalized.Manuscript
#print axioms SelfNormalized.Manuscript.two_term
#print axioms SelfNormalized.Manuscript.two_term_zero
#print axioms SelfNormalized.Manuscript.four_moments
#print axioms SelfNormalized.Manuscript.higher_order

#print axioms SelfNormalized.Manuscript.coefficient_structure
