import FittedFaceBerry
import SampleCovarianceCore
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalThird EmpiricalReservoir EmpiricalGaussian EmpiricalMoments ProjectedSandwich EmpiricalPrice
/-- The fitted conditional Gaussian comparison, on its genuine full-sample
high-probability event. A finite third moment suffices even for atomic rows.
All constants precede the sample size, population and nonrandom probability level. -/
theorem primitive_conditional_linear (p:ℕ){η κ Λ M:ℝ}(ep:0<η)(eh:η≤1/2)(kp:0<κ)(Lp:0<Λ)(mp:0≤M):
    ∃V:ℝ,0<V ∧ conditionalLinear (p:=p+1) η M κ Λ V:=by
  let β:=η/2
  have b0:0<β:=half_pos ep
  have b1:β≤1/2:=by dsimp [β];linarith only [eh]
  obtain ⟨T,tp,tc⟩:=critical_range p b0 b1
  obtain ⟨K,D,k1,dp,rows⟩:=sample_covariance_core (p+1) (Λ:=Λ) kp mp
  obtain ⟨H,hp,fit⟩:=fitted_face_berry (p+1) (half_pos kp) (show 0<Λ+κ/2 by positivity) kp k1 tp.le
  obtain ⟨_,_,rank⟩:=corr_critical p false b0 b1 (half_pos kp) (show 0<Λ+κ/2 by positivity)
  let V:=max D H
  refine ⟨V,dp.trans_le (le_max_left ..),?_⟩
  intro n _ P std mom spec μ h
  have root:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast NeZero.pos n))
  obtain ⟨S,prob,safe⟩:=rows n P std mom spec
  refine ⟨S,prob.trans (mul_le_mul_of_nonneg_right (le_max_left ..) root.le),?_⟩
  intro x xgood Q A avg du dg sp b bI t
  have dS(j):0 < inSample x j j:=lt_of_lt_of_le (by norm_num:0<(1/4:ℝ)) (dg j)
  have sQ:standardRows Q:=standardizedFitted_std x dS
  have gs:gram A=Matrix.of (CubeDensityChart.corrEntries (inSample x)):=factor_corr x (half_pos kp) sp
  have fac:gram A=correl Q:=by dsimp only [Q];rw [normalized_cov];exact gs
  have dA(j):gram A j j=1:=by rw [fac];exact (sQ j).2
  have sA:spectrum (gram A) (κ/2) (Λ+κ/2):=by rw [fac];exact scatter_cov_spectrum Q sp
  have mass:diagonalCdf A false t=b:=(rank A A dA dA sA sA 0 (by norm_num) (fun _ _=>by simp) b bI b bI).1
  have bt:|t|≤T:=tc A dA b bI mass
  have coef(j i k:Fin (p+1)):|rawCoeff t j i k|≤T:=by
    dsimp only [rawCoeff];split
    · rw [abs_div];norm_num;nlinarith only [tp,bt]
    · simpa using tp.le
  have bound:=fit n x (safe x xgood) avg du sQ sp A fac (rawCoeff t) coef (fun _=>t)
  have posJ:0≤conditionalBudget x:=by dsimp only [conditionalBudget];positivity
  exact bound.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (mul_nonneg root.le posJ))
end SelfNormalized.OrdinaryCLT
#print axioms SelfNormalized.OrdinaryCLT.primitive_conditional_linear
