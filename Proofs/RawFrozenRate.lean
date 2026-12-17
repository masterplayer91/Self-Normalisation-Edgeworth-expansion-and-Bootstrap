import RawComponentBounds
import RawFrozenCenter
import Mathlib.Data.Nat.Choose.Cast
open MeasureTheory Real Set Filter Finset Matrix
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments CubeDensityChart EmpiricalCube EmpiricalGaussian CubeTensorMoments
set_option maxHeartbeats 700000

theorem omitted_weights {z t:ℝ}(hz:0≤z)(upper:z≤1/4)(eq:2*t=z-z^2):
    |z*(sqrt (1-z))⁻¹^4-z|≤64*z^2 ∧ |t*(sqrt (1-2*z))⁻¹^6-z/2|≤64*z^2:=by
  have a:0<1-z:=by linarith
  have b:0<1-2*z:=by linarith
  have u:(sqrt (1-z))⁻¹^4=1/(1-z)^2:=by rw [inv_pow,show sqrt (1-z)^4=(sqrt (1-z)^2)^2 by ring,sq_sqrt a.le,one_div]
  have v:(sqrt (1-2*z))⁻¹^6=1/(1-2*z)^3:=by rw [inv_pow,show sqrt (1-2*z)^6=(sqrt (1-2*z)^2)^3 by ring,sq_sqrt b.le,one_div]
  have e: z*(1/(1-z)^2)-z=(z^2*(2-z))/(1-z)^2:=by field_simp;ring
  have f: t*(1/(1-2*z)^3)-z/2=(z^2*(5-12*z+8*z^2))/(2*(1-2*z)^3):=by
    rw [show t=(z-z^2)/2 by linarith only [eq]];field_simp [b.ne'];ring
  have p:0≤2-z:=by linarith
  have q:0≤5-12*z+8*z^2:=by nlinarith only [upper,sq_nonneg z]
  have qmax:5-12*z+8*z^2≤5:=by nlinarith only [hz,mul_nonneg hz (sub_nonneg.mpr upper)]
  have low:1/4≤(1-z)^2:=by nlinarith only [upper,sq_nonneg (1/2-z)]
  have hl:(1/2:ℝ)≤1-2*z:=by linarith
  have lo:1/8≤(1-2*z)^3:=by convert pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/2) hl 3 using 1 <;> norm_num
  rw [u,v,e,f,abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg z) p) (sq_nonneg _)),
    abs_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg z) q) (by positivity))]
  constructor
  · apply (div_le_iff₀ (sq_pos_of_pos a)).mpr
    nlinarith only [mul_nonneg (sq_nonneg z) hz,mul_le_mul_of_nonneg_left low (sq_nonneg z),sq_nonneg z]
  · apply (div_le_iff₀ (show 0<2*(1-2*z)^3 by positivity)).mpr
    nlinarith only [mul_le_mul_of_nonneg_left qmax (sq_nonneg z),mul_le_mul_of_nonneg_left lo (sq_nonneg z),sq_nonneg z]

theorem uniform_frozen_center {p}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    ∃L:ℝ,0<L ∧ ∀P:RowLaw p,∀{M:ℝ},0≤M→standardRows P→spectralBounds P κ K→momentBound P 6 M→
      ∀a∈Icc η (1-η),∀C:ℝ,∀n:ℕ,4≤n→
      let A:=canonicalFactor P
      let R:=Matrix.of (correl P)
      let r:=factorRadius A a
      r<C→|frozenCenter P A R⁻¹ r C ((n:ℝ)⁻¹) ((n.choose 2:ℝ)/(n:ℝ)^3)-(a+sectionTwoSymbol P a/(n:ℝ))|≤L*ratePrice n M:=by
  obtain ⟨B,bp,wt⟩:=uniform_raw_components (p:=p) kp Kp ep
  refine ⟨64*B,by positivity,?_⟩
  intro P M mp std spec mom a ac C n hn A R r cap
  have nn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  let z:ℝ:=(n:ℝ)⁻¹
  let t:ℝ:=(n.choose 2:ℝ)/(n:ℝ)^3
  have nz:0<z:=inv_pos.mpr nn
  have small:z≤1/4:=by rw [one_div];exact inv_anti₀ (by norm_num) (show (4:ℝ)≤n by exact_mod_cast hn)
  have et:2*t=z-z^2:=by dsimp [t,z];rw [Nat.cast_choose_two];field_simp;ring
  have om1:0<1-z:=by linarith only [small]
  have om2:0<1-2*z:=by linarith only [small]
  have sy:R.transpose=R:=by ext i j;change (∫x:Vec p,x j*x i ∂(P:Measure _))=∫x:Vec p,x i*x j ∂(P:Measure _);exact integral_congr_ae (ae_of_all _ fun x=>mul_comm ..)
  have se:spectrum R κ K:=OrdinaryCLT.scatter_cov_spectrum P spec
  have fac:A*A.transpose=R:=EmpiricalPrice.gram_factorOf _ (EmpiricalPrice.ps_of_spectrum _ sy kp.le se)
  have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact (std i).2
  have zz:=gram_correlation_chart kp Kp ep ac A dg (show spectrum (A*A.transpose) κ K by rw [fac];exact se)
  rw [fac] at zz
  have lv:radiusCDF A r=a:=(gaussian_cube_level A dg ep (ep.trans_le ac.1) ac.2).2.2.2
  have f:=actual_frozen_center P mom A R⁻¹ (by rw [fac];exact zz.1) zz.2.2.1 zz.2.2.2.1 cap kp Kp std spec fac z t
    (sqrt_pos.mpr om1) (sqrt_pos.mpr om2) (sq_sqrt om1.le) (sq_sqrt om2.le)
  have mo3:=Manuscript.marginalMomentLower P (by norm_num) (by norm_num:(3:ℝ)≤6) mom
  have sum:single4 P A r+paired33 P A r/2=sectionTwoSymbol P a:=raw_second_split P std mo3 A r
  let w₁:=z*(sqrt (1-z))⁻¹^4;let w₂:=t*(sqrt (1-2*z))⁻¹^6
  let X:=single4 P A r;let Y:=paired33 P A r
  have exactprice:frozenCenter P A R⁻¹ r C z t-(a+sectionTwoSymbol P a/(n:ℝ))=(w₁-z)*X+(w₂-z/2)*Y:=by
    rw [f,lv,←sum];change a+w₁*X+w₂*Y-(a+(X+Y/2)/(n:ℝ))=_
    dsimp only [z];ring
  rw [exactprice]
  obtain ⟨h1,h2⟩:=omitted_weights nz.le small et
  have price:|X|+|Y|≤B*(1+M):=wt P mp std spec mom a ac
  have m₁:=mul_le_mul_of_nonneg_right h1 (abs_nonneg X);have m₂:=mul_le_mul_of_nonneg_right h2 (abs_nonneg Y)
  apply (abs_add_le ..).trans;rw [abs_mul,abs_mul]
  apply (add_le_add m₁ m₂).trans
  have S:=mul_le_mul_of_nonneg_left price (show 0≤64*z^2 by positivity)
  unfold ratePrice;dsimp only [z] at S ⊢;convert S using 1 <;>ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.uniform_frozen_center
