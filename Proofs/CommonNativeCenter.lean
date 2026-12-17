import RetainedCenterCombination
import RawNativeCenterConvention
open MeasureTheory Real Set Filter Finset
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments GaussianReference BootstrapInterpolation EmpiricalReservoir EmpiricalGaussian EmpiricalCube EmpiricalOrdinary
open PolynomialBandShift (Frame)
set_option maxHeartbeats 750000

/-- All four actual retained native interpolation modes at a common
compact set of covariance, precision and radius/level parameters. -/
theorem native_retained_center {p k:ℕ}[NeZero k](F:Frame (p+1) k 4)(K:Set (Nuisance (p+1)))(hk:IsCompact K)
    (O:Set (EV k×ℝ×ℝ))(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2.2)∈O)
    (q c:Family0 (p+1))(g4:Family4 (p+1))(g33:Family33 (p+1))
    (w:EV k×ℝ×ℝ→Vec (p+1))(wd:ContDiff ℝ 11 w)(wp:∀x j,0≤w x j){R:ℝ}(cut:∀x,R<‖x‖→∀j,w x j=1)
    (rad J:ℝ)(upper:2*J≤rad)(wb:∀x i,w x i≤J)(agree:EqOn w (fun y=>qcalibratedWidth q c g4 g33 (packedChart F y)) O)
    (dg:∀e∈K,∀i,e.1 i i=1)(dt:∀e∈K,0<Matrix.det e.2.1)(qp:∀e∈K,0<q (e.1,e.2.2))(qc:∀e∈K,q (e.1,e.2.2)<rad)
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(fr:∀j,ContDiff ℝ 7 (fun e=>g4 e j))(tr:∀j l,ContDiff ℝ 7 (fun e=>g33 e j l))
    {κ Λ D:ℝ}(kp:0<κ)(lp:0<Λ)(dp:0≤D):
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw (p+1)){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      spectralBounds P κ Λ→(∀ᵐx ∂(P:Measure (Vec (p+1))),‖x‖≤D*sqrt n)→∀(A H:Mat (p+1))(a:ℝ),
      A*A.transpose=correl P→((A*A.transpose:Entries (p+1)),(H:Entries (p+1)),a)∈K→H*(A*A.transpose)=1→
      let e:Nuisance (p+1):=(A*A.transpose,H,a)
      |(∑j∈range 4,weightedRow (n:=n) F P A w wd.continuous.measurable a j)-
        finiteRankCenter (fun j=>leadingReference j rad q c g4 g33 e) (rankCoupling P) Prod.fst (fun u=>A.mulVec u.2) e.1
          (n:ℝ)⁻¹ ((n.choose 2:ℝ)/(n:ℝ)^3)|≤B*ratePrice n M:=by
  let proj:=fun e:Nuisance (p+1)=>(e.1,e.2.2)
  let S:=proj '' K
  have sc:IsCompact S:=hk.image (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have inS:∀u∈S,(packedScatter F u.1,(0:ℝ),u.2)∈O:=by rintro _ ⟨e,he,rfl⟩;exact inc e he
  obtain ⟨L,Lp,hL⟩:=native_low_coverage F K hk O op inc q c g4 g33 w wd wp cut rad J upper wb agree dg dt qp qc qr cr fr tr kp lp dp
  have total:=center_from_two_prices F S sc K O op inS q c g4 g33 w wd wp cut rad J upper wb agree kp lp dp
  have allm:=total (by
    refine ⟨L,Lp,?_⟩
    filter_upwards [hL] with n hn
    intro _ P M mp st mom sp cap A H a fac _ inv _ e mem L z τ
    let h:=(sqrt (n:ℝ))⁻¹
    have hz:h^2=z:=by dsimp only [h,z];rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
    let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,a))
    have mu:MeasurableSet U:=positive_cube_measurable _ _ (packed_faces_meas _) (width_meas F wd.continuous.measurable h (h,a))
    obtain ⟨h1,h2⟩:=hn P mp st mom sp cap A H a fac mem inv mu
    simp only [coupled_single_convention,coupled_pair_convention] at h1 h2
    constructor
    · simpa only [weightedRow,Nat.choose_one_right,Function.iterate_one,Nat.cast_one,signedFourthMean,rankCoupling,L,e,ratePrice,
        z,inv_pow,sq_sqrt (Nat.cast_nonneg _),mul_div_assoc] using h1
    · simpa only [weightedRow,signedPairedMean,rankCoupling,L,e,ratePrice,τ,z,inv_pow,sq_sqrt (Nat.cast_nonneg _),
        mul_div_assoc] using h2)
  obtain ⟨B,bp,pr⟩:=allm
  refine ⟨B,bp,?_⟩
  filter_upwards [pr] with n hn
  intro _ P M mp st mom sp cap A H a fac mem inv
  exact hn P mp st mom sp cap A H a fac (dg _ mem) inv ⟨_,mem,rfl⟩ mem
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.native_retained_center
