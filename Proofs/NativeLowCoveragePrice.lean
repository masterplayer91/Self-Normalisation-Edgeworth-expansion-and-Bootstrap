import NativeThirdCoveragePrice
import NativeLeadingIntegrability
import NativePriceCoefficients
import FiniteOmissionParity
import ActualLowIntegralPrices
open MeasureTheory Real Set Finset Filter Function
open scoped BigOperators Topology Matrix
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand EmpiricalGaussian GaussianReference
open BootstrapInterpolation EmpiricalReservoir EmpiricalCalibration EmpiricalEndpoint CubeTensorMoments EmpiricalCube
open PolynomialBandShift (Frame)
set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

def coupledSingle4 {p:ℕ}(R:Entries p)(A:Mat p)(J:PathDomain p→ℝ)(z:ℝ)(b:Bool)(x:Vec p×Vec p):ℝ:=
  paramRows 4 0 J (z,coupledRow R A b x,chosenRow R 0 0 false)
def coupledPair33 {p:ℕ}(R:Entries p)(A:Mat p)(J:PathDomain p→ℝ)(z:ℝ)(b d:Bool)(x y:Vec p×Vec p):ℝ:=
  paramRows 3 3 J (z,coupledRow R A b x,coupledRow R A d y)

/-- The first two native finite Gaussian-replacement terms, including their
finite omission covariance and the actual signed expectations of fourth and
paired third derivative jets. -/
theorem native_low_coverage {p k:ℕ}[NeZero k](F:Frame (p+1) k 4)(K:Set (Nuisance (p+1)))(hk:IsCompact K)
    (O:Set (EV k×ℝ×ℝ))(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2.2)∈O)
    (q c:FisherState (p+1)→ℝ)(g4:FisherState (p+1)→Tensor (p+1) 4)(g33:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (W:EV k×ℝ×ℝ→Vec (p+1))(wd:ContDiff ℝ 11 W)(wp:∀x j,0≤W x j){R:ℝ}(cut:∀x,R<‖x‖→∀j,W x j=1)
    (rad M:ℝ)(capR:2*M≤rad)(bound:∀v i,W v i≤M)(orig:EqOn W (fun x=>qcalibratedWidth q c g4 g33 (packedChart F x)) O)
    (dg:∀e∈K,∀i,e.1 i i=1)(dt:∀e∈K,0<Matrix.det e.2.1)(qp:∀e∈K,0<q (e.1,e.2.2))(qc:∀e∈K,q (e.1,e.2.2)<rad)
    (qr:ContDiff ℝ 7 q)(cr:ContDiff ℝ 7 c)(fr:∀j,ContDiff ℝ 7 (fun e=>g4 e j))(tr:∀j l,ContDiff ℝ 7 (fun e=>g33 e j l))
    {κ Λ D:ℝ}(kp:0<κ)(lp:0<Λ)(dp:0≤D):
    ∃C:ℝ,0<C ∧ ∀ᶠ n:ℕ in atTop,∀P:RowLaw (p+1),∀{M₆:ℝ},0≤M₆→standardRows P→momentBound P 6 M₆→
    spectralBounds P κ Λ→(∀ᵐx ∂(P:Measure (Vec (p+1))),‖x‖≤D*sqrt n)→
    ∀(A H:Mat (p+1))(a:ℝ),A*A.transpose=correl P→((A*A.transpose:Entries (p+1)),(H:Entries (p+1)),a)∈K→H*(A*A.transpose)=1→
      let h:=(sqrt (n:ℝ))⁻¹
      let z:=h^2
      let R':Entries (p+1):=A*A.transpose
      let e:Nuisance (p+1):=(R',H,a)
      let U:=positiveCube (faceCoordinates F) (widthOnState F W h (h,a))
      let Q:=packedLaw F P h
      let G:=projectedNormal F h A (referenceScatter F P h)
      let ν:=(P:Measure (Vec (p+1))).prod (Occupancy.gaussianColumn (p+1))
      let L:=coupledSingle4 R' A (leadingReference 1 rad q c g4 g33 e) z
      let T:=coupledPair33 R' A (leadingReference 2 rad q c g4 g33 e) z
      ∀mu:MeasurableSet U,
        |(n:ℝ)*((step G)^[n-1] ((defect Q G) (indicatorTest U mu))).value 0-z*(∫x,L true x-L false x ∂ν)|≤ C*(1+M₆)/(n:ℝ)^2 ∧
        |(n.choose 2:ℝ)*((step G)^[n-2] ((defect Q G)^[2] (indicatorTest U mu))).value 0-
            ((n.choose 2:ℝ)/(n:ℝ)^3)*(∫w,fourDiff T w.1 w.2 ∂ν.prod ν)|≤ C*(1+M₆)/(n:ℝ)^2:=by
  obtain ⟨B,bp,gauss⟩:=packed_gaussian_cube_majority F 10 (by decide) kp lp W wd wp cut
  let proj:=fun e:Nuisance (p+1)=>(e.1,e.2.2)
  let K₀:=proj '' K
  have hK₀:IsCompact K₀:=hk.image (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have in₀:∀u∈K₀,(packedScatter F u.1,(0:ℝ),u.2)∈O:=by rintro _ ⟨e,he,rfl⟩;exact inc e he
  have g1:=native_deleted_germ (m:=1) F K₀ hK₀ O op in₀ q c g4 g33 W wd.continuous.measurable rad M capR bound orig
  have g2:=native_deleted_germ (m:=2) F K₀ hK₀ O op in₀ q c g4 g33 W wd.continuous.measurable rad M capR bound orig
  have small:Tendsto (fun n:ℕ=>((sqrt (n:ℝ))⁻¹)^2) atTop (𝓝 0):=by
    have t:Tendsto (fun n:ℕ=>(n:ℝ)^(1/2:ℝ)) atTop atTop:=(tendsto_rpow_atTop (by norm_num:0<(1/2:ℝ))).comp tendsto_natCast_atTop_atTop
    simpa only [Real.sqrt_eq_rpow,zero_pow,OfNat.ofNat_ne_zero,ne_eq,not_false_eq_true] using t.inv_tendsto_atTop.pow 2
  have i1:=small.eventually (native_leading_integrability 4 0 (by decide) (by decide) 1 rad q c g4 g33 K hk dg dt qp qc (qr.of_le (by decide)) (cr.of_le (by decide)) (fun j=>(fr j).of_le (by decide)) (fun j l=>(tr j l).of_le (by decide)))
  have i2:=small.eventually (native_leading_integrability 3 3 (by decide) (by decide) 2 rad q c g4 g33 K hk dg dt qp qc qr cr fr tr)
  obtain ⟨_,_,_,_,_,_,cost⟩:=native_integrated_cost F dp
  obtain ⟨L₂,J,lp',jp,env⟩:=branch_moment_budget F
  obtain ⟨K₁,k₁,pr1⟩:=one_curve_price (E:=EV k)
  obtain ⟨K₂,k₂,pr2⟩:=two_curve_price (E:=EV k)
  let C:=1+2*(K₁*B)*J+12*(K₂*B)*L₂*J
  have cp:0<C:=by dsimp [C];positivity
  refine ⟨C,cp,?_⟩
  filter_upwards [gauss,g1,g2,i1,i2,eventually_ge_atTop (6:ℕ)] with n gauss g1 g2 i1 i2 big
  intro P M₆ mp std mom spec cap A H a fac mem inv h z R' e U Q G ν L T mu
  have n0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  letI : NeZero n:=⟨by omega⟩
  letI:IsProbabilityMeasure (P:Measure (Vec (p+1))):=P.2
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr n0)
  have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt (show 1≤(n:ℝ) by exact_mod_cast (show 1≤n by omega)))
  have hs:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt n0.le,mul_inv_cancel₀ n0.ne']
  have cap':∀ᵐy ∂(P:Measure (Vec (p+1))),h*‖y‖≤D:=cap.mono (fun y hy=>by
    change (sqrt (n:ℝ))⁻¹*‖y‖≤D;rw [inv_mul_eq_div,div_le_iff₀ (sqrt_pos.mpr n0)];exact hy)
  let m:=nativePair F P h A
  let S:=fun d:ℕ=>(step G)^[n-d] (indicatorTest U mu)
  obtain ⟨mt,mQ,mG⟩:=native_maps_given F P std h A fac
  obtain ⟨iJ,_⟩:=cost P mp std mom A fac h h0.le h1 cap'
  obtain ⟨wi,m₂,m₆⟩:=env P mp std mom
  have sp:spectrum (A*A.transpose) κ Λ:=by rw [fac];intro x;simpa only [GaussianOrthant.bil,mul_assoc] using spec x
  have reg(d:ℕ)(hd:d≤3):ContDiff ℝ 10 (S d).value ∧ ∀j≤10,∀x,‖iteratedFDeriv ℝ j (S d).value x‖≤B:=by
    obtain ⟨f,close,sf,bf⟩:=gauss (n-d) (by omega) (by omega) A sp (referenceScatter F P h) (reference_low_zero ..) (h,a) mu
    have eq:(S d).value=f.value:=funext fun x=>sub_eq_zero.mp (abs_nonpos_iff.mp (close x))
    rw [eq];exact ⟨sf,bf⟩
  have r1:=reg 1 (by decide);have r2:=reg 2 (by decide)
  have same(d)(hd:d≤2):((step G)^[n-d] ((defect Q G)^[d] (indicatorTest U mu))).value 0=retainedIntegral ν m d (S d).value 0:=by
    rw [((step_commutes_defect Q G G).iterate_iterate (n-d) d) (indicatorTest U mu)]
    have r:=reg d (by omega)
    exact kernel_retained_integral ν m (native_measurable ..) mt iJ Q G mQ mG d (S d) bp
      (r.1.of_le (by exact_mod_cast (show 3*d≤10 by omega))) (fun j ji=>r.2 j (by omega)) 0
  let V:=fun b x=>normalizedBranch F A x b
  let wt:=fun x=>h*branchWeight F x
  have eqR (b)(x)(f:EV k→ℝ):m.R b x f=curveRem (V b x) (wt x) f:=by
    have v:=native_amplitude_budget F P A fac h b x
    rw [Marks.R,v.1,v.2.1,v.2.2.1];rfl
  have w0(x):0≤branchWeight F x:=zero_le_one.trans (branch_weight_one F x)
  have mem₀:(R',a)∈K₀:=⟨e,mem,rfl⟩
  have diag:∀i,R' i i=1:=dg e mem
  have normV(b x):‖V b x‖≤1:=normalized_branch_unit F A diag x b
  let ξ:=coupledRow R' A
  let v₀:=chosenRow R' 0 0 false
  have coeff1 (b:Bool)(x:Vec (p+1)×Vec (p+1))(i:ℕ)(ir:i≤10):
      rowCoefficient i 0 (rowPlanePath (liftedAmplitude (V b x) (wt x) (S 1).value) (0,0) (0,wt x) 0)=
        h^i*paramRows i 0 (leadingReference 1 rad q c g4 g33 e) (z,ξ b x,v₀):=by
    let Z:Fin 1→Vec (p+1)×Vec (p+1):=fun _=>x
    let br:Fin 1→Bool:=fun _=>b
    have g:=g1 A H a mem₀ diag inv (fun l=>(Z l).1) (fun l=>A.mulVec (Z l).2) br mu
    apply actual_one_price_coefficient F A Z br h z R' H q a rad _ _ _ (ξ b x) v₀ i (r1.1.of_le (by exact_mod_cast ir))
    change (fun u=>((step (projectedNormal F h A (referenceScatter F P h)))^[n-1] (indicatorTest U mu)).value _) =ᶠ[𝓝 0] _
    rw [reference_scatter_eq F P A h fac]
    convert g using 1
  have coeff2 (b d:Bool)(x y:Vec (p+1)×Vec (p+1))(i j:ℕ)(le:i+j≤10):
      rowCoefficient i j (rowPlanePath (twoAmplitudeLift (V b x) (V d y) (wt x) (wt y) (S 2).value) (origin₂ 0) (ax₂₁ (wt x)) (ax₂₂ (wt y)))=
        h^(i+j)*paramRows i j (leadingReference 2 rad q c g4 g33 e) (z,ξ b x,ξ d y):=by
    let Z:Fin 2→Vec (p+1)×Vec (p+1):=![x,y]
    let br:Fin 2→Bool:=![b,d]
    have g:=g2 A H a mem₀ diag inv (fun l=>(Z l).1) (fun l=>A.mulVec (Z l).2) br mu
    apply actual_two_price_coefficient F A Z br h z R' H q a rad _ _ _ (ξ b x) (ξ d y) i j (r2.1.of_le (by exact_mod_cast le))
    change (fun u=>((step (projectedNormal F h A (referenceScatter F P h)))^[n-2] (indicatorTest U mu)).value _) =ᶠ[𝓝 0] _
    rw [reference_scatter_eq F P A h fac]
    convert g using 1
  have odd (i j:ℕ)(od:Odd (i+j))(d:ℝ)(u v:RawRow (p+1)):
      paramRows i j (leadingReference d rad q c g4 g33 e) (z,u,v)=0:=
    odd_finite_reference i j od ..
  have pt1 (b x):|m.R b x (S 1).value 0-h^4*L b x|≤(K₁*B)*(h*branchWeight F x)^6:=by
    have P:=pr1 bp r1.1 r1.2 (V b x) (wt x) 0 (normV _ _) (mul_nonneg h0.le (w0 _))
    dsimp only at P;rw [coeff1 b x 3 (by decide),coeff1 b x 5 (by decide),coeff1 b x 4 (by decide),odd 3 0 (by decide) 1 (ξ b x) v₀,odd 5 0 (by decide) 1 (ξ b x) v₀,mul_zero,mul_zero] at P
    rw [eqR];exact P rfl rfl
  have pt2 (b d x y):|m.R b x (m.R d y (S 2).value) 0-h^6*T b d x y|≤(K₂*B)*((h*branchWeight F x)^5*(h*branchWeight F y)^3+(h*branchWeight F x)^4*(h*branchWeight F y)^4+(h*branchWeight F x)^3*(h*branchWeight F y)^5):=by
    have P:=pr2 bp r2.1 r2.2 (V b x) (V d y) (wt x) (wt y) 0 (normV _ _) (normV _ _) (mul_nonneg h0.le (w0 _)) (mul_nonneg h0.le (w0 _))
    dsimp only at P;rw [coeff2 b d x y 4 3 (by decide),coeff2 b d x y 3 4 (by decide),coeff2 b d x y 3 3 (by decide),odd 4 3 (by decide) 2 (ξ b x) (ξ d y),odd 3 4 (by decide) 2 (ξ b x) (ξ d y),mul_zero] at P
    simp_rw [eqR];exact P rfl rfl
  have price1:=actual_first_integral_price ν m (native_measurable ..) iJ n h0.le hs (mul_nonneg (zero_le_one.trans k₁) bp) bp (branchWeight F) w0 wi
    (jet_of_frechet (r1.1.of_le (by decide)) (fun i ir=>r1.2 i (by omega))) 0 L (fun b=>(i1 e mem P mp std mom A fac rfl b b).1) pt1
  have price2:=actual_second_integral_price ν m (native_measurable ..) iJ n h0.le hs (mul_nonneg (zero_le_one.trans k₂) bp) bp (branchWeight F) w0 wi
    (jet_of_frechet (r2.1.of_le (by decide)) (fun i ir=>r2.2 i (by omega))) 0 T (fun b d=>(i2 e mem P mp std mom A fac rfl b d).2) pt2
  have hz4:(n:ℝ)*h^4=z:=by change (n:ℝ)*h^4=h^2;linear_combination h^2*hs
  have hz6:h^6=1/(n:ℝ)^3:=by
    field_simp;linear_combination ((n:ℝ)^2*h^4+n*h^2+1)*hs
  have r0:0≤∫x,(branchWeight F x)^6 ∂ν:=integral_nonneg (fun _=>by positivity)
  have m2p:0≤∫x,(branchWeight F x)^2 ∂ν:=integral_nonneg (fun _=>sq_nonneg _)
  have cb₁:2*(K₁*B)*J≤C:=by dsimp only [C];nlinarith only [show 0≤12*(K₂*B)*L₂*J by positivity]
  have cb₂:12*(K₂*B)*L₂*J≤C:=by dsimp only [C];nlinarith only [show 0≤2*(K₁*B)*J by positivity]
  constructor
  · have e1:=same 1 (by decide)
    rw [iterate_one] at e1;rw [e1,←hz4,show (n:ℝ)*retainedIntegral ν m 1 (S 1).value 0-((n:ℝ)*h^4)*(∫x,L true x-L false x ∂ν)=
        (n:ℝ)*(retainedIntegral ν m 1 (S 1).value 0-h^4*(∫x,L true x-L false x ∂ν)) by ring,abs_mul,abs_of_nonneg n0.le]
    apply price1.trans;apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    calc _≤2*(K₁*B)*(J*(1+M₆)):=mul_le_mul_of_nonneg_left m₆ (by positivity)
         _≤_:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right cb₁ (by linarith)
  · rw [same 2 (by decide),show (n.choose 2:ℝ)/(n:ℝ)^3=(n.choose 2:ℝ)*h^6 by rw [hz6];ring,
        show (n.choose 2:ℝ)*retainedIntegral ν m 2 (S 2).value 0-((n.choose 2:ℝ)*h^6)*(∫w,fourDiff T w.1 w.2 ∂ν.prod ν)=
        (n.choose 2:ℝ)*(retainedIntegral ν m 2 (S 2).value 0-h^6*(∫w,fourDiff T w.1 w.2 ∂ν.prod ν)) by ring,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    apply price2.trans;apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have bnd:=mul_le_mul m₂ m₆ r0 lp'.le
    have fin:=mul_le_mul_of_nonneg_left bnd (show 0≤12*(K₂*B) by positivity)
    calc _ ≤ (12*(K₂*B)*L₂*J)*(1+M₆):=by convert fin using 1 <;>ring
         _ ≤ _:=mul_le_mul_of_nonneg_right cb₂ (by linarith)
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_low_coverage
