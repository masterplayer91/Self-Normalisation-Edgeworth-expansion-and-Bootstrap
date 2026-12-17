import IndependentScales
import IndependentStructure
noncomputable section
namespace SelfNormalized.IndependentExpansion
open Specification RowCoefficient Experiments GrowingGaussian MeasureTheory ProbabilityTheory Real
open scoped BigOperators

theorem coarseIndependent {n p:ℕ}(hn:0<n)(hp:0<p)(P:RowLaw p)(A:Matrix (Fin p) (Fin p) ℝ)
    (μ:Fin p→Measure ℝ)[∀j,IsProbabilityMeasure (μ j)]
    (pop:(P:Measure (Vec p))=Measure.pi μ)(std:standardRows P)
    {κ K q M z:ℝ}(hk:0<κ)(hK:0<K)(M0:0≤M)(hq:3≤q)(mom:momentBound P q M)
    (sp:spectralBounds P κ K)(fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (zz:z=0∨z=1)(zero:z=0→∀i, (∫t:ℝ,t^3 ∂μ i)=0)
    (B:Set (Vec p))(rect:isRectangle B):
    |rectangleMass P n B-expansion P A B 2 n|≤
       (1+uniformOrderConstant 2 (gaussianOrderConstant κ) M)*(1+errorScale q z n p):=by
  let E:=uniformOrderConstant 2 (gaussianOrderConstant κ) M
  have g0:0≤gaussianOrderConstant κ:=by unfold gaussianOrderConstant;positivity
  have E0:0≤E:=by dsimp [E,uniformOrderConstant];apply Finset.sum_nonneg;intro j _;apply Finset.sum_nonneg;intro d _;positivity
  have el:0≤ell p:=by dsimp [ell];linarith [log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have t0:0≤tailScale n p q:=by unfold tailScale;positivity
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  letI:IsProbabilityMeasure (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))):=Measure.pi.instIsProbabilityMeasure _
  have pu:rectangleMass P n B≤1:=measureReal_le_one
  have pl:0≤rectangleMass P n B:=ENNReal.toReal_nonneg
  have gu:gaussianBoundary A B 0≤1:=measureReal_le_one
  have gl:0≤gaussianBoundary A B 0:=ENNReal.toReal_nonneg
  have d:|rectangleMass P n B-gaussianBoundary A B 0|≤1:=abs_le.mpr ⟨by linarith,by linarith⟩
  rcases zz with rfl|rfl
  · have z:∀i j k,third P i j k=0:=by
      intro i j k;rw [(diagonalMoments P μ pop std).2,zero rfl];simp
    rw [zeroTwoTerms_q P A B n hq mom std z]
    apply d.trans
    simp only [errorScale,zero_mul,zero_pow (by decide : 2≠0),add_zero]
    change 1≤(1+E)*(1+tailScale n p q);nlinarith [mul_nonneg E0 t0]
  · have h:=coarsePopulationCoef (s:=2) hn hp P A B hq M0 hk hK std mom sp fac rect (j:=1) (by decide)
    simp only [pow_one] at h
    rw [expansion_two_terms,←sub_sub]
    apply (abs_sub _ _).trans ((add_le_add d h).trans _)
    simp only [errorScale,one_mul]
    change 1+E*(1+wScale n p^2)≤(1+E)*(1+(tailScale n p q+wScale n p^2))
    nlinarith [sq_nonneg (wScale n p),mul_nonneg E0 t0]

end SelfNormalized.IndependentExpansion
