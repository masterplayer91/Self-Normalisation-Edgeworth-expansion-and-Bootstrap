import CubicAction
noncomputable section
namespace SelfNormalized.RowCoefficient
open Specification Experiments MeasureTheory Real Finset GrowingGaussian
open scoped BigOperators Matrix

/-- The source-jet coefficient agrees identically, for arbitrary dependence,
with the manuscript's formula in translation derivatives. -/
theorem firstCoefficient_eq {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))
    {κ K q M:ℝ}(hp:0<κ)(hK:0<K)(hq:3≤q)(mom:momentBound P q M)(std:standardRows P)
    (spec:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)(hB:MeasurableSet B):
    signedCoefficient P A B 2 1=firstCorrection P A B:=by
  let E:=fun w=>evalWord (gaussianBoundary A B) w 0
  let D:=translationD A B
  obtain ⟨iv,_,lower,_,_⟩:=population_precision P A hp hK std spec fac
  have perm (i j:Fin p):E [.inr j,.inl i]=E [.inl i,.inr j]:=
    boundary_word_perm A _ iv (inv_pos.mpr hK) lower hB (List.Perm.swap _ _ [])
  have eqs (i j:Fin p):2*(third P j j i*E [.inl i,.inr j])=
      -(if i=j then third P j j i*D [j] else 0)-∑l,third P j j i*correl P j l*D [j,i,l]:=by
    have m:=mixedCubicDerivative P A B hp hK std spec fac hB i j
    change 2*E [.inl i,.inr j]= -(if i=j then D [j] else 0)-∑l,correl P j l*D [j,i,l] at m
    calc _=third P j j i*(2*E [.inl i,.inr j]):=by ring
         _=_:=by rw [m,mul_sub,Finset.mul_sum];simp only [mul_neg,mul_ite,mul_zero,mul_assoc]
  have total:=congrArg (fun f:Fin p→Fin p→ℝ=>∑i,∑j,f i j) (funext fun i=>funext (eqs i))
  simp only [Finset.sum_sub_distrib,Finset.sum_neg_distrib,←Finset.mul_sum,Finset.sum_ite_eq,Finset.mem_univ,if_true] at total
  have flip:(∑i,∑j,∑l,third P j j i*correl P j l*D [j,i,l])=(∑j,∑i,∑l,third P j j i*correl P j l*D [j,i,l]):=Finset.sum_comm
  rw [flip] at total
  have init:=firstAction P A B std (cubicMomentBound P hq mom)
  change signedCoefficient P A B 2 1=(∑i,∑j,∑k,third P i j k/6*E [.inl i,.inl j,.inl k])+
      (∑i,∑j,third P j j i/2*E [.inl i,.inr j])+∑i,∑j,third P j j i/2*E [.inr j,.inl i] at init
  simp_rw [perm,div_mul_eq_mul_div,←Finset.sum_div] at init
  rw [init,firstCorrection]
  change _=(∑i,∑j,∑k,third P i j k*E [.inl i,.inl j,.inl k])/6-
    (∑j,third P j j j*D [j])/2-(∑j,∑i,∑l,third P j j i*correl P j l*D [j,i,l])/2
  linarith

theorem explicitTwoTerms {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))(n:ℕ)
    {κ K q M:ℝ}(hp:0<κ)(hK:0<K)(hq:3≤q)(mom:momentBound P q M)(std:standardRows P)
    (spec:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)(hB:MeasurableSet B):
    expansion P A B 2 n=gaussianBoundary A B 0+(sqrt n)⁻¹*firstCorrection P A B:=by
  rw [expansion_two_terms,firstCoefficient_eq P A B hp hK hq mom std spec fac hB]

theorem zeroTwoTerms_q {p}(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)(B:Set (Vec p))(n:ℕ)
    {q M:ℝ}(hq:3≤q)(mom:momentBound P q M)(std:standardRows P)(z:∀i j l,third P i j l=0):
    expansion P A B 2 n=gaussianBoundary A B 0:=
  MomentJets.zero_third_tensor_two_term P (cubicMomentBound P hq mom) std z A B n

end SelfNormalized.RowCoefficient
