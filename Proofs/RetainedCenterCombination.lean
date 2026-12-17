import NativeSignedRankRows
import RankRetainedEndpoint
import NativeZeroRow
import NativeThirdCoveragePrice
import FiniteRankCenter
import NativeLeadingIntegrability
open MeasureTheory Real Set Filter Finset
open scoped Topology ContDiff BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments GaussianReference BootstrapInterpolation EmpiricalReservoir EmpiricalGaussian EmpiricalCube EmpiricalOrdinary
open PolynomialBandShift (Frame)

/-- The finite-n binomially weighted terms, including their signs. -/
def weightedRow {p k n:ℕ}(F:Frame p k 4)(P:RowLaw p)(A:Mat p)(w:EV k×ℝ×ℝ→Vec p)(wm:Measurable w)(a:ℝ)(j:ℕ):ℝ:=
  let h:=(sqrt (n:ℝ))⁻¹
  let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,a))
  let I:=indicatorTest U (positive_cube_measurable _ _ (packed_faces_meas F) (width_meas F wm h (h,a)))
  let Q:=packedLaw F P h
  let G:=projectedNormal F h A (referenceScatter F P h)
  (n.choose j:ℝ)*((step G)^[n-j] ((defect Q G)^[j] I)).value 0

def signedFourthMean {p:ℕ}(D:ℕ→PathDomain p→ℝ)(P:RowLaw p)(A:Mat p)(e:Nuisance p)(z:ℝ):ℝ:=
  ∫u,fourthRemainder (D 1) e.1 0 z u.1 (A.mulVec u.2) ∂rankCoupling P

def signedPairedMean {p:ℕ}(D:ℕ→PathDomain p→ℝ)(P:RowLaw p)(A:Mat p)(e:Nuisance p)(z:ℝ):ℝ:=
  ∫u,pairedRemainder (D 2) e.1 0 z u.1.1 u.2.1 (A.mulVec u.1.2) (A.mulVec u.2.2) ∂(rankCoupling P).prod (rankCoupling P)

/-- Combine the actual signed single and double deletion prices with the
Gaussian zero term and the priced triple deletion. The cohort of sample sizes
and all constants are independent of P, trial probability, and matrix factor. -/
theorem center_from_two_prices {p k:ℕ}[NeZero p][NeZero k](F:Frame p k 4)
    (K:Set (Entries p×ℝ))(kc:IsCompact K)(N:Set (Nuisance p))(O:Set (EV k×ℝ×ℝ))(op:IsOpen O)
    (inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (q c:Family0 p)(g4:Family4 p)(g33:Family33 p)(w:EV k×ℝ×ℝ→Vec p)(wd:ContDiff ℝ 11 w)(wp:∀x j,0≤w x j)
    {R:ℝ}(cut:∀v,R<‖v‖→∀j,w v j=1)(C J:ℝ)(upper:2*J≤C)(wb:∀x i,w x i≤J)
    (agree:EqOn w (fun y=>qcalibratedWidth q c g4 g33 (packedChart F y)) O)
    {κ Λ D:ℝ}(kp:0<κ)(lp:0<Λ)(dp:0≤D)
    (prices:∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      spectralBounds P κ Λ→(∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→∀(A H:Mat p)(a:ℝ),
      A*A.transpose=correl P→(∀i,(A*A.transpose) i i=1)→H*(A*A.transpose)=1→(A*A.transpose,a)∈K→
      let e:Nuisance p:=(A*A.transpose,H,a)
      e∈N→let L:=fun j:ℕ=>leadingReference j C q c g4 g33 e
      let z:=(n:ℝ)⁻¹;let τ:=(n.choose 2:ℝ)/(n:ℝ)^3
      |weightedRow (n:=n) F P A w wd.continuous.measurable a 1-z*signedFourthMean L P A e z|≤B*ratePrice n M ∧
      |weightedRow (n:=n) F P A w wd.continuous.measurable a 2-τ*signedPairedMean L P A e z|≤B*ratePrice n M):
    ∃B:ℝ,0<B ∧ ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      spectralBounds P κ Λ→(∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→∀(A H:Mat p)(a:ℝ),
      A*A.transpose=correl P→(∀i,(A*A.transpose) i i=1)→H*(A*A.transpose)=1→(A*A.transpose,a)∈K→
      let e:Nuisance p:=(A*A.transpose,H,a)
      e∈N→ |(∑j∈range 4,weightedRow (n:=n) F P A w wd.continuous.measurable a j)-
        finiteRankCenter (fun j=>leadingReference j C q c g4 g33 e) (rankCoupling P) Prod.fst (fun u=>A.mulVec u.2) e.1
          (n:ℝ)⁻¹ ((n.choose 2:ℝ)/(n:ℝ)^3)|≤B*ratePrice n M:=by
  obtain ⟨B,bp,pr⟩:=prices
  have zero:=zero_native_field F kc op inc q c g4 g33 w wd.continuous.measurable upper wb agree
  obtain ⟨H3,hp,h3⟩:=native_third_coverage F K kc O op inc q c g4 g33 w wd wp cut C J upper wb agree kp lp dp
  refine ⟨2*B+H3,by positivity,?_⟩
  filter_upwards [pr,zero,h3] with n p12 p0 p3
  intro _ P M mp st mom spec cap A H a fac dg iv ak e en
  let z:=(n:ℝ)⁻¹
  let τ:=(n.choose 2:ℝ)/(n:ℝ)^3
  let T:=weightedRow (n:=n) F P A w wd.continuous.measurable a
  let L:=fun j:ℕ=>leadingReference j C q c g4 g33 e
  let h:=(sqrt (n:ℝ))⁻¹
  let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,a))
  have mu:MeasurableSet U:=positive_cube_measurable _ _ (packed_faces_meas _) (width_meas F wd.continuous.measurable h (h,a))
  have z₀:=p0 P A H a ak dg iv fac mu
  have am:h^2=z:=by dsimp only [h,z];rw [inv_pow,sq_sqrt (Nat.cast_nonneg _)]
  have t0:T 0=L 0 (((z,0),0),0):=by
    dsimp only [T,weightedRow];rw [Nat.choose_zero_right,Nat.cast_one,one_mul,Nat.sub_zero,Function.iterate_zero_apply]
    rw [←am];simpa only [L,leadingReference,e,Nat.cast_zero,h] using z₀
  have ⟨t1,t2⟩:=p12 P mp st mom spec cap A H a fac dg iv ak en
  have t3:=p3 P mp st mom spec cap A H a fac ak dg iv mu
  have bd:|T 3|≤H3*ratePrice n M:=by
    change |(n.choose 3:ℝ)*_|≤_;rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    simpa only [ratePrice,mul_div_assoc] using t3
  let f:=z*signedFourthMean L P A e z
  let b:=τ*signedPairedMean L P A e z
  change |T 1-f|≤_ at t1;change |T 2-b|≤_ at t2
  change |(∑j∈range 4,T j)-(L 0 (((z,0),0),0)+f+b)|≤_
  rw [show (∑j∈range 4,T j)=T 0+T 1+T 2+T 3 by simp [sum_range_succ],t0]
  rw [show L 0 (((z,0),0),0)+T 1+T 2+T 3-(L 0 (((z,0),0),0)+f+b)=(T 1-f)+(T 2-b)+T 3 by ring]
  apply (abs_add_le ..).trans;apply (add_le_add (abs_add_le ..) le_rfl).trans
  exact (add_le_add (add_le_add t1 t2) bd).trans_eq (by ring)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.center_from_two_prices
