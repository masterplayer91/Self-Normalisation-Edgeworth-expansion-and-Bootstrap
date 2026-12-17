import PackedClosedInterpolation
import NativePackedBudget
open MeasureTheory Real Set Finset Filter
open scoped NNReal BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand
open EmpiricalGaussian GaussianReference BootstrapInterpolation EmpiricalReservoir EmpiricalCalibration EmpiricalEndpoint
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ]
variable [MeasurableSpace Θ][BorelSpace Θ]

/-- Native full-sample quartic replacement. It compares the original
physical sample with the first four signed Gaussian row-replacement terms.
The constants are fixed before the sample size, parent, sixth budget,
trial level and translation. -/
theorem native_physical_expansion {p k}[NeZero p][NeZero k](F:Frame p k 4){κ Λ b ρ R D:ℝ}
    (kp:0<κ)(lp:0<Λ)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(dp:0≤D)
    (w:EV k×Θ→Vec p)(wd:ContDiff ℝ 13 w)(wp:∀x j,0≤w x j)(cut:∀x,R<‖x‖→∀j,w x j=1):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀P:RowLaw p,∀{M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    spectralBounds P κ Λ→localBand F P b ((n:ℝ)^9) ρ→(∀ᵐy ∂(P:Measure (Vec p)),‖y‖≤D*sqrt n)→
    ∀A:Mat p,A*A.transpose=correl P→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=positiveCube (faceCoordinates F) (widthOnState F w h t)
    let Q:=packedLaw F P h
    let G:=projectedNormal F h A (referenceScatter F P h)
    ∀mu:MeasurableSet U,∀x:EV k,
    |(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {y|x+∑i,physicalLift F h (y i)∈U}-
      ∑j∈range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect Q G)^[j] (indicatorTest U mu))).value x|
       ≤ C*(1+M)/(n:ℝ)^2:=by
  obtain ⟨B,H,b0,h0,use⟩:=packed_closed_sixth_replacement F kp lp bp r0 r1 w wd wp cut
  obtain ⟨C,L,K,c0,l0,k0,env⟩:=native_integrated_cost F dp
  let m:=16*B+H*C^4*L^3*K
  have m0:0≤m:=by dsimp [m];positivity
  refine ⟨1+m,by positivity,?_⟩
  filter_upwards [use,eventually_ge_atTop (1:ℕ)] with n use n1
  intro P M mp std mom sp gap cap A gram t h U Q G mu x
  let ν:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let marks:=nativePair F P h A
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have s1:1≤(n:ℝ):=by exact_mod_cast n1
  have hle:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt s1)
  have sc:∀ᵐy ∂(P:Measure (Vec p)),h*‖y‖≤D:=cap.mono (fun y hy=>by
    change (sqrt (n:ℝ))⁻¹*‖y‖≤D
    rw [inv_mul_eq_div,div_le_iff₀ (sqrt_pos.mpr np)];exact hy)
  obtain ⟨ij,cost,wi,q₂,q₆⟩:=env P mp std mom A gram h hp.le hle sc
  obtain ⟨mt,mP,mG⟩:=native_maps_given F P std h A gram
  have spec:spectrum (A*A.transpose) κ Λ:=by rw [gram];intro v;simpa only [GaussianOrthant.bil,mul_assoc] using sp v
  have e:=use P std gap A spec (referenceScatter F P h) (reference_low_zero ..) t mu ν marks
    (native_measurable ..) mP mG mt ij productEnvelope (fun z=>zero_le_one.trans (product_envelope_one z)) wi C cost x
  let map:=fun y:Rows n p=>fun i=>physicalLift F h (y i)
  have pres:MeasurePreserving map (Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))) (Measure.pi (fun _:Fin n=>Q)):=by
    apply measurePreserving_pi;intro i;exact ⟨physicalLift_meas F h,rfl⟩
  have ms:MeasurableSet {z:Fin n→EV k|x+∑i,z i∈U}:=mu.preimage (by fun_prop)
  have same:(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real {y|x+∑i,physicalLift F h (y i)∈U}=
      (Measure.pi (fun _:Fin n=>Q)).real {z|x+∑i,z i∈U}:=congrArg ENNReal.toReal (pres.measure_preimage ms.nullMeasurableSet)
  rw [same];apply e.trans;apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have pos₂:0≤∫z,productEnvelope z^2 ∂ν:=integral_nonneg (fun _=>sq_nonneg _)
  have pos₆:0≤∫z,productEnvelope z^6 ∂ν:=integral_nonneg (fun _=>by positivity)
  have u:=mul_le_mul (pow_le_pow_left₀ pos₂ q₂ 3) q₆ pos₆ (pow_nonneg l0.le 3)
  have v:=mul_le_mul_of_nonneg_left u (mul_nonneg h0 (pow_nonneg c0 4))
  dsimp only [m];nlinarith only [v,mul_nonneg b0 mp,mp]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_physical_expansion
