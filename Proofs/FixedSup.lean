import FixedUniform
noncomputable section
namespace SelfNormalized.FixedRectangle
open MeasureTheory Specification Experiments RowCoefficient Finset Real PopulationAssembly CoarseSample GrowingGaussian Filter
open scoped BigOperators Matrix
theorem supremum_of_central (p:ℕ)(hp:0<p) {q M κ K b ρ rank:ℝ} (hq:3≤q)(q4:q≤4)(M0:0≤M)(kp:0<κ)(Kp:0<K)(rp:0<rank)
    (central:∀k,0<k→k≤p→Central k q M κ K b ρ):
    ∃C:ℝ,0<C ∧ ∀n:ℕ,0<n→∀(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ),
      standardRows P→momentBound P q M→spectralBounds P κ K→(∀i j,(∑l,A i l*A j l)=correl P i j)→
      projectedGap P ⌈rank*(1+log n)⌉₊ b ρ→twoTermError P A n≤C/(n:ℝ)^((q-2)/2):=by
  obtain ⟨C,cp,th⟩:=fixed_of_central p hp hq q4 M0 kp Kp rp central
  refine ⟨C,cp,?_⟩
  intro n hn P A std mom spec fac gap
  apply csSup_le
  · exact ⟨_,Set.univ,⟨fun _=>Set.univ,fun _=>inferInstance,by ext x;simp⟩,rfl⟩
  · rintro x ⟨S,rS,rfl⟩
    have h:=th n hn P A std mom spec fac gap S rS
    rw [explicitTwoTerms P A S n kp Kp hq mom std spec fac (rectangleMeas rS),sub_add_eq_sub_sub] at h
    exact h
end SelfNormalized.FixedRectangle
