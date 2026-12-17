import SignedTripleCoverage
import NativeAmplitudeJets
import NativeDeletionGerm
import NativeAmplitudeBudget
open MeasureTheory Real Set Finset Filter Function
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalGaussian GaussianReference
open BootstrapInterpolation EmpiricalReservoir EmpiricalCalibration EmpiricalEndpoint CubeTensorMoments EmpiricalCube
open PolynomialBandShift (Frame)
set_option maxHeartbeats 900000

/-- Actual third binomial term for quartic physical coverage, uniformly
at order n⁻² with linear sixth-moment cost, with no symmetry requirement
on the population or any independence between coordinates. -/
theorem native_third_coverage {p k:ℕ}[NeZero p][NeZero k](F:Frame p k 4)(K:Set (Entries p×ℝ))(hk:IsCompact K)
    (O:Set (EV k×ℝ×ℝ))(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (q c:Entries p×ℝ→ℝ)(g4:Entries p×ℝ→Tensor p 4)(g33:Entries p×ℝ→Slots p 3→Slots p 3→ℝ)
    (W:EV k×ℝ×ℝ→Vec p)(wd:ContDiff ℝ 11 W)(wp:∀x j,0≤W x j){R:ℝ}(cut:∀x,R<‖x‖→∀j,W x j=1)
    (rad M:ℝ)(capR:2*M≤rad)(bound:∀v i,W v i≤M)
    (orig:EqOn W (fun x=>qcalibratedWidth q c g4 g33 (packedChart F x)) O)
    {κ Λ D:ℝ}(kp:0<κ)(lp:0<Λ)(dp:0≤D):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀P:RowLaw p,∀{M₆:ℝ},0≤M₆→standardRows P→momentBound P 6 M₆→
    spectralBounds P κ Λ→(∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→
    ∀(A H:Mat p)(a:ℝ),A*A.transpose=correl P→((A*A.transpose:Entries p),a)∈K→(∀i,(A*A.transpose) i i=1)→H*(A*A.transpose)=1→
      let h:=(sqrt (n:ℝ))⁻¹
      let U:=positiveCube (faceCoordinates F) (widthOnState F W h (h,a))
      let Q:=packedLaw F P h
      let G:=projectedNormal F h A (referenceScatter F P h)
      ∀mu:MeasurableSet U,(n.choose 3:ℝ)*|((step G)^[n-3] ((defect Q G)^[3] (indicatorTest U mu))).value 0|
         ≤ C*(1+M₆)/(n:ℝ)^2:=by
  obtain ⟨B,bp,gauss⟩:=packed_gaussian_cube_majority F 10 (by decide) kp lp W wd wp cut
  have germ:=native_deleted_germ (m:=3) F K hk O op inc q c g4 g33 W wd.continuous.measurable rad M capR bound orig
  obtain ⟨_,_,_,_,_,_,cost⟩:=native_integrated_cost F dp
  obtain ⟨L,J,lp',jp,env⟩:=branch_moment_budget F
  obtain ⟨K₃,k₃,price⟩:=retained_third_price (Ω:=Vec p×Vec p) (E:=EV k)
  refine ⟨1+K₃*B*L^2*J,by positivity,?_⟩
  filter_upwards [gauss,germ,eventually_ge_atTop (6:ℕ)] with n gauss germ big
  intro P M₆ mp std mom spec cap A H a fac mem diag inv h U Q G mu
  have n0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  letI : NeZero n:=⟨by omega⟩
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr n0)
  have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt (show 1≤(n:ℝ) by exact_mod_cast (show 1≤n by omega)))
  have hs:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt n0.le,mul_inv_cancel₀ n0.ne']
  have cap':∀ᵐy ∂(P:Measure (Vec p)),h*‖y‖≤D:=cap.mono (fun y hy=>by
    change (sqrt (n:ℝ))⁻¹*‖y‖≤D;rw [inv_mul_eq_div,div_le_iff₀ (sqrt_pos.mpr n0)];exact hy)
  let ν:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
  letI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  let m:=nativePair F P h A
  let S:Test (EV k):=(step G)^[n-3] (indicatorTest U mu)
  obtain ⟨mt,mQ,mG⟩:=native_maps_given F P std h A fac
  obtain ⟨iJ,_⟩:=cost P mp std mom A fac h h0.le h1 cap'
  obtain ⟨wi,m₂,m₆⟩:=env P mp std mom
  have sp:spectrum (A*A.transpose) κ Λ:=by rw [fac];intro x;simpa only [GaussianOrthant.bil,mul_assoc] using spec x
  obtain ⟨f,close,sf,bf⟩:=gauss (n-3) (by omega) (by omega) A sp (referenceScatter F P h) (reference_low_zero ..) (h,a) mu
  have eq:S.value=f.value:=funext fun x=>sub_eq_zero.mp (abs_nonpos_iff.mp (close x))
  have sS:ContDiff ℝ 10 S.value:=eq ▸ sf
  have bS(i)(ir:i≤10)(x):‖iteratedFDeriv ℝ i S.value x‖≤B:=by rw [eq];exact bf i ir x
  have sm:∀b x,m.u b x=(h*branchWeight F x)•normalizedBranch F A x b 0 ∧
      m.s b x=(h*branchWeight F x)^2•normalizedBranch F A x b 1 ∧
      m.k b x=(h*branchWeight F x)^3•normalizedBranch F A x b 2+(h*branchWeight F x)^4•normalizedBranch F A x b 3:=by
    intro b x;have h':=native_amplitude_budget F P A fac h b x;exact ⟨h'.1,h'.2.1,h'.2.2.1⟩
  have zero (b:Fin 3→Bool)(Z:Fin 3→Vec p×Vec p):=
    germ A H a mem diag inv (fun i=>(Z i).1) (fun i=>A.mulVec (Z i).2) b mu
  have z(b:Fin 3→Bool)(Z:Fin 3→Vec p×Vec p):=
    actual_triple_odd F A h Z b sS _ (by
      change (fun u=>((step (projectedNormal F h A (referenceScatter F P h)))^[n-3] (indicatorTest U mu)).value _) =ᶠ[𝓝 0] _
      rw [reference_scatter_eq F P A h fac];exact zero b Z)
      (fun u=>reflected_retained ..)
  have pp:=price ν m n h B h0.le hs bp (branchWeight F) (fun x=>zero_le_one.trans (branch_weight_one F x)) wi
    (fun b x=>normalizedBranch F A x b) (fun b x=>normalized_branch_unit F A diag x b) sm S.value sS bS 0
    (fun a b c x y z'=>z ![c,b,a] ![z',y,x])
  have eqs:=kernel_retained_integral ν m (native_measurable ..) mt iJ Q G mQ mG 3 S bp (sS.of_le (by decide)) (fun i ir=>bS i (by omega)) 0
  rw [((step_commutes_defect Q G G).iterate_iterate (n-3) 3) (indicatorTest U mu)]
  rw [show ((defect Q G)^[3] ((step G)^[n-3] (indicatorTest U mu))).value 0=retainedIntegral ν m 3 S.value 0 from eqs]
  apply pp.trans;apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have m2p:0≤∫x,(branchWeight F x)^2 ∂ν:=integral_nonneg (fun _=>sq_nonneg _)
  have m6p:0≤∫x,(branchWeight F x)^6 ∂ν:=integral_nonneg (fun _=>by positivity)
  have bnd:=mul_le_mul (pow_le_pow_left₀ m2p m₂ 2) m₆ m6p (sq_nonneg L)
  have fin:=mul_le_mul_of_nonneg_left bnd (mul_nonneg k₃.le bp)
  nlinarith only [fin,mp]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_third_coverage
