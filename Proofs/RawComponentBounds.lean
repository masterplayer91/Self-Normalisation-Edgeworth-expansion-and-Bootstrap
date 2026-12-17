import RawSignedIntegration
import SpectralRankCharts
open MeasureTheory Real Set Filter Finset Matrix
open scoped Topology BigOperators ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments CubeDensityChart EmpiricalCube EmpiricalGaussian CubeTensorMoments OperatorCylinder RowCoefficient EmpiricalCalibration

theorem paired_tensor_component {p}[NeZero p](P:RowLaw p)(A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){r:ℝ}(rp:0<r):
    paired33 P A r/2=CubeTensorMoments.bil (rawPaired (correl P,(H:Entries p),r)) (moment P 3) (moment P 3):=by
  let s:RawCubeShape p:=(correl P,H,r)
  let h:=cubeRawMark s
  have mk(w):evalWord (gaussianBoundary A (cube r)) w 0=h w:=true_raw_mark A H iv dh rp w 0 (by simp)
  let f:=fun w:List (Slot p)=>∑k∈range (w.length+1),cubicWord P (w.take k)*cubicWord P (w.drop k)
  have m(w): (1/2)*(f w*evalWord (gaussianBoundary A (cube r)) w 0)=CubeTensorMoments.bil (cubePairWeight w) (moment P 3) (moment P 3)*h w:=by
    rw [←weight_pair,mk];change (1/2)*(f w*h w)=(f w/2)*h w;ring
  have eq:=boxActionSmul 6 (1/2) (fun w=>f w*evalWord (gaussianBoundary A (cube r)) w 0)
  simp_rw [m] at eq
  rw [right_bil] at eq
  change boxAction 6 (fun w=>f w*evalWord (gaussianBoundary A (cube r)) w 0)/2=_
  rw [show ∀v:ℝ,v/2=(1/2)*v by intro v;ring,←eq];rfl

theorem uniform_raw_components {p}[NeZero p]{κ K η:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    ∃L:ℝ,0<L ∧ ∀P:RowLaw p,∀{M:ℝ},0≤M→standardRows P→spectralBounds P κ K→momentBound P 6 M→
      ∀a∈Icc η (1-η),
      let A:=canonicalFactor P
      let r:=factorRadius A a
      |single4 P A r|+|paired33 P A r|≤L*(1+M):=by
  have eta:0<2*η:=by positivity
  obtain ⟨C,cp,tot⟩:=raw_family_scaled_chart (p:=p) kp Kp eta
  obtain ⟨D,dp,par⟩:=family_scaled_chart (p:=p) (K:=K) kp eta (fun _=>0) (fun _ _=>0) (rawFamily33 p) (fun s hs=>
    ⟨contDiffAt_const,fun _=>contDiffAt_const,(spectral_raw_symbol kp Kp (half_pos eta) hs 2).2.2⟩)
  refine ⟨C+3*D,by positivity,?_⟩
  intro P M mp std sp mom a ac A r
  have h:a∈Icc ((2*η)/2) (1-(2*η)/2):=by simpa only [show (2*η)/2=η by ring] using ac
  have ct:= (tot P mp std sp mom 1).size a h;have pt:=(par P mp std sp mom 1).size a h
  let R:=Matrix.of (correl P)
  have sy:R.transpose=R:=by ext i j;change (∫x:Vec p,x j*x i ∂(P:Measure _))=∫x:Vec p,x i*x j ∂(P:Measure _);exact integral_congr_ae (ae_of_all _ fun x=>mul_comm ..)
  have se:spectrum R κ K:=OrdinaryCLT.scatter_cov_spectrum P sp
  have fac:A*A.transpose=R:=EmpiricalPrice.gram_factorOf _ (EmpiricalPrice.ps_of_spectrum _ sy kp.le se)
  have spec:spectrum (A*A.transpose) κ K:=by rw [fac];exact se
  have zz:=gram_correlation_chart kp Kp ep ac A (fun i=>by rw [fac];exact (std i).2) spec
  rw [fac] at zz
  have pa:=paired_tensor_component P A R⁻¹ (by rw [fac];exact zz.1) zz.2.2.1 zz.2.2.2.1
  have pfa:familySymbol (fun _=>0) (fun _ _=>0) (rawFamily33 p) P a=paired33 P A r/2:=by
    rw [pa];simp only [familySymbol,rawFamily33,rawRankInput,lin,zero_mul,sum_const_zero,zero_add,
      show scatterRadius p (correl P,a)=r from zz.2.2.2.2.1];rfl
  have mo3:=Manuscript.marginalMomentLower P (by norm_num) (by norm_num:(3:ℝ)≤6) mom
  have sum:single4 P A r+paired33 P A r/2=sectionTwoSymbol P a:=raw_second_split P std mo3 A r
  simp only [Nat.cast_one,div_one,ratePrice,one_pow,←sum] at ct
  simp only [Nat.cast_one,div_one,ratePrice,one_pow,pfa] at pt
  have sqrtb:sqrt (1+M)≤1+M:=by nlinarith only [sq_sqrt (show 0≤1+M by linarith),sqrt_nonneg (1+M),mp,sq_nonneg M]
  have ab:|single4 P A r|≤|single4 P A r+paired33 P A r/2|+|paired33 P A r/2|:=by convert abs_sub (single4 P A r+paired33 P A r/2) (paired33 P A r/2) using 1 <;> ring
  rw [abs_div,abs_of_pos (by norm_num:(0:ℝ)<2)] at pt ab
  linarith only [ab,pt,ct,mul_le_mul_of_nonneg_left sqrtb cp.le,mul_le_mul_of_nonneg_left sqrtb dp.le]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.uniform_raw_components
