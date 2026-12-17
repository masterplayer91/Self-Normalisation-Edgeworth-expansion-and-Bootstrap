import NativeOrthantContinuation
import PrimitiveOrthantCores
import CoordinateNoiseMoment
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalThird PolynomialBandShift ProjectedSandwich ShiftedInversion EmpiricalCalibration BootstrapInterpolation
/-- Uniform fixed-dimensional orthant Berry--Esseen for the genuine linear
iid row law and its exact covariance-matched Gaussian. There is no smoothing,
nonlattice or absolute-continuity assumption on the rows. -/
theorem primitive_orthant_berry (p:ℕ)[NeZero p]{κ Λ M:ℝ}(kp:0<κ)(mp:0≤M):
    ∃C:ℝ,0≤C ∧ ∀(P:RowLaw p), (∀i,(∫x:Vec p,x i ∂(P:Measure (Vec p)))=0)→
      momentBound P 3 M→spectralBounds P κ Λ→∀(A:Matrix (Fin p) (Fin p) ℝ),
      A*A.transpose=correl P→∀(n:ℕ),1≤n→∀{h:ℝ},0<h→(n:ℝ)*h^2=1→∀t:Vec p,
      |cdf (sums ((P:Measure (Vec p)).map (fun z=>h • z)) n) t-cdf (factorLaw A) t|≤C*h:=by
  obtain ⟨B,bp,cores⟩:=primitive_pair_cores p (Λ:=Λ) mp kp
  let G:=p+2
  obtain ⟨s,b,H,sp,b0,H0,reg⟩:=native_orthant_continuation (Ω:=Vec p) G (show p+1<G by dsimp [G];omega)
    (show 0<(1/2:ℝ) by norm_num) bp (show 0<κ/2 by linarith)
  let a:=(G:ℝ)*(4*Real.pi/s)*(∫z:EV p,‖z‖ ∂compactNoise p)
  have ap:0≤a:=by dsimp only [a];exact mul_nonneg (by positivity) (integral_nonneg (fun _=>norm_nonneg _))
  let J:=(p:ℝ)*M+((p:ℝ)*sqrt Λ)^3*(p*4)
  let C:=2*b+H*J+2*p*(2*sqrt (Real.pi/(κ/4)))*(2*a+sqrt Λ+16*J/κ)
  have jc:0≤J:=by dsimp [J];positivity
  have cp:0≤C:=by dsimp only [C];positivity
  refine ⟨C,cp,?_⟩
  intro P mean mom spec A fac n hn h hp scale t
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let σ:=4*Real.pi*h/s
  let N:=coordinateNoise p G σ
  obtain ⟨raw,ref⟩:=cores P mean mom spec A fac
  obtain ⟨ni,ne⟩:=coordinate_noise_first p G σ
  have ns:(∫z:Vec p,‖z‖ ∂N)≤a*h:=by
    apply ne.trans_eq;dsimp only [a,σ];rw [abs_of_pos (by positivity)];ring
  have hy:=reg (P:Measure (Vec p)) (freq p) id A.mulVec measurable_id (factor_m A) raw ref n hn hp scale (lowerBox t) (lowerBox_meas t)
  exact original_orthant_gaussian P A fac mom kp mean (spectral_diagonal P spec) n hn h hp scale N ni b0 H0 ns t hy

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.primitive_orthant_berry
