import CubicFaceSymbol
open MeasureTheory ProbabilityTheory Real Finset Set
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion OperatorCylinder GrowingGaussian Specification FixedDimension ProjectionDisk CutProjection RowCoefficient Experiments
open ProjectedSandwich (factorLaw event)
def meanParams {p:ℕ} (u:Fin p→ℝ) : Params p:=Sum.elim u (fun _=>0)

theorem mean_word_evaluation {p:ℕ} (A:Matrix (Fin p) (Fin p) ℝ) (I:Fin p→Set ℝ)
    (w:List (Fin p)) (v:Fin p→ℝ) :
    evalWord (gaussianBoundary A (Set.univ.pi I)) (w.map Sum.inl) (meanParams v)=
      ddWord (factorBox A I) w v := by
  induction w generalizing v with
  | nil=>
    unfold factorBox gaussianBoundary
    simp [evalWord,ddWord,meanParams,ShiftedInversion.freq,Matrix.mulVec,dotProduct,Measure.real]
  | cons j w ih=>
    change deriv (fun t:ℝ=>evalWord _ _ (Function.update (meanParams v) (.inl j) (meanParams v (.inl j)+t))) 0=_
    have eq (t:ℝ): Function.update (meanParams v) (.inl j) (meanParams v (.inl j)+t)=
        meanParams (perturb v j t):=by
      funext s;cases s with
      | inl i=>
        by_cases e:i=j
        · subst i;simp [meanParams,perturb]
        · simp [meanParams,perturb,e]
      | inr i=>simp [meanParams]
    simp_rw [eq,ih];rfl


theorem cubic_face_correction {k:ℕ}(P:RowLaw k)(A:Matrix (Fin k) (Fin k) ℝ)(n:ℕ)(s:Fin k→Bool)(t:V k)
    {q M κ K:ℝ}(q3:3≤q)(kp:0<κ)(Kp:0<K)(mom:momentBound P q M)(std:standardRows P)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j):
    (∫x in event s t,frozenReference P A n 0 x ∂factorLaw A)=(factorLaw A).real (event s t)+
    (sqrt (n:ℝ))⁻¹*(∑i,∑j,∑l,third P i j l*ddWord (factorBox A (fun j=>Ici (t j))) [i,j,l] 0)/6:=by
  obtain ⟨iv,_,lo,_,_⟩:=GrowingGaussian.population_precision P A kp Kp std sp fac
  obtain ⟨ba,ab⟩:=frozen_inverse A iv
  have diag (j:Fin k):(A*A.transpose) j j=1:=(fac j j).trans (std j).2
  let S:=OperatorCylinder.faceSet univ (1:V k) t
  let I:=fun j:Fin k=>Ici (t j)
  have ident:S=Set.univ.pi I:=by ext x;simp [S,OperatorCylinder.faceSet,I,Set.mem_pi];rfl
  have ms:MeasurableSet S:=ident ▸ MeasurableSet.univ_pi (fun j=>measurableSet_Ici)
  have ev:=FixedDimension.eventMeas s t
  have mass₀:gaussianBoundary A S 0=(factorLaw A).real (event s t):=by
    rw [←ProjectedSandwich.factorLaw_boundary A S ms];simpa only [setIntegral_const,smul_eq_mul,mul_one] using
      (mixed_factor_integral A diag s t (fun _=>1)).symm
  have v:=canonical_mixed_orthant A (frozenInverse A) (A*A.transpose)⁻¹ ba ab diag iv (inv_pos.mpr Kp) lo s t (meanTerms P n)
  rw [mean_density_mass P A n t q3 kp Kp mom std sp fac _ ev,v]
  have z:meanParams (0:V k)=0:=by funext x;cases x <;> rfl
  have w(i j l:Fin k):evalWord (gaussianBoundary A S) [.inl i,.inl j,.inl l] 0=
      ddWord (factorBox A I) [i,j,l] 0:=by
    rw [ident];simpa only [z,List.map_cons,List.map_nil] using mean_word_evaluation A I [i,j,l] 0
  dsimp only [meanTerms]
  simp only [List.map_cons,List.sum_cons,atom_sum,Fintype.sum_prod_type]
  change (1*gaussianBoundary A S 0+∑i,∑j,∑l,(_*third P i j l/6)*evalWord (gaussianBoundary A S) _ 0)=_
  simp_rw [w];rw [one_mul,mass₀];congr 1
  simp only [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;apply sum_congr rfl;intro l _;ring
#print axioms cubic_face_correction
end SelfNormalized.EmpiricalCube
