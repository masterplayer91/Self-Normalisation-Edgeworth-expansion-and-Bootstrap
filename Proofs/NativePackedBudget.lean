import PackedMomentCost
import PhysicalGramMatch
import ProductSixthEnvelope
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalReservoir BootstrapInterpolation EmpiricalCalibration GaussianReference
open PolynomialBandShift (Frame)

/-- The third-order one-row error costs h³ times the third power of a
single envelope for the data row and its independent Gaussian reference.
Only the observed row has a deterministic scaled support bound. -/
theorem native_pair_cost {p k}(F:Frame p k 4){D:ℝ}(dp:0≤D):
    ∃C:ℝ,0≤C ∧ ∀P:RowLaw p,standardRows P→∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→
    ∀h:ℝ,0≤h→h≤1→(∀ᵐx ∂(P:Measure (Vec p)),h*‖x‖≤D)→
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    ∀ᵐz ∂μ, (nativePair F P h A).Jsum z≤C*h^3*(productEnvelope z)^3:=by
  obtain ⟨U,up,obj⟩:=native_cost_object F D dp
  obtain ⟨V,vp,ref⟩:=native_cost_reference F
  refine ⟨U+V,add_nonneg up vp,?_⟩
  intro P std A fac h hp h1 cap μ
  haveI:IsProbabilityMeasure (P:Measure (Vec p)):=P.2
  have pm:MeasurePreserving Prod.fst μ (P:Measure (Vec p)):=⟨measurable_fst,by simp [μ]⟩
  filter_upwards [pm.quasiMeasurePreserving.ae cap] with z hz
  have o:=obj P A h hp z hz
  have r:=ref P std A fac h hp h1 z
  have e:‖z.1‖≤productEnvelope z:=by unfold productEnvelope;linarith only [norm_nonneg z.2]
  have f:1+‖z.2‖≤productEnvelope z:=by unfold productEnvelope;linarith only [norm_nonneg z.1]
  have one:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) e 3) (mul_nonneg up (pow_nonneg hp 3))
  have two:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) f 3) (mul_nonneg vp (pow_nonneg hp 3))
  unfold Marks.Jsum
  nlinarith only [o,r,one,two]

/-- All requirements of the marked interpolation hold for the empirical
experiment and the Gaussian with the specified population covariance. -/
theorem native_integrated_cost {p k}[NeZero p](F:Frame p k 4){D:ℝ}(dp:0≤D):
    ∃C L K:ℝ,0≤C ∧ 0<L ∧ 0<K ∧ ∀P:RowLaw p,∀{M:ℝ},0≤M→standardRows P→momentBound P 6 M→
    ∀A:Matrix (Fin p) (Fin p) ℝ,A*A.transpose=correl P→ ∀h:ℝ,0≤h→h≤1→(∀ᵐx ∂(P:Measure (Vec p)),h*‖x‖≤D)→
    let μ:=(P:Measure (Vec p)).prod (Occupancy.gaussianColumn p)
    let m:=nativePair F P h A
    (∀b,Integrable (m.J b) μ) ∧
    (∫z,m.Jsum z ∂μ)≤(C*(∫z,productEnvelope z^3 ∂μ))*h^3 ∧
    (∀j:ℕ,j≤6→Integrable (fun z=>productEnvelope z^j) μ) ∧
    (∫z,productEnvelope z^2 ∂μ)≤L ∧ (∫z,productEnvelope z^6 ∂μ)≤K*(1+M):=by
  obtain ⟨C,cp,pair⟩:=native_pair_cost F dp
  obtain ⟨L,K,lp,kp,mom⟩:=product_sixth_envelope p
  refine ⟨C,L,K,cp,lp,kp,?_⟩
  intro P M mp std moments A fac h hp h1 cap μ m
  have ⟨ii,bb₁,bb₂⟩:=mom P mp std moments
  have cost:=pair P std A fac h hp h1 cap
  have me:=native_measurable F P A h
  have maj:Integrable (fun z:Vec p×Vec p=>C*h^3*(productEnvelope z)^3) μ:=(ii 3 (by decide)).const_mul _
  have ij(b:Bool):Integrable (m.J b) μ:=by
    have meas:Measurable (m.J b):=by
      unfold Marks.J primitiveCost
      exact ((me.k b).norm.add (((me.s b).add (me.k b)).norm.mul ((((me.u b).add (me.s b)).add (me.k b)).norm.add (me.u b).norm))).add ((((me.u b).add (me.s b)).add (me.k b)).norm.pow_const _)
    apply maj.mono' meas.aestronglyMeasurable
    filter_upwards [cost] with z hz
    rw [Real.norm_eq_abs,abs_of_nonneg (m.Jp b z)]
    apply LE.le.trans _ hz
    cases b <;> unfold Marks.Jsum <;> linarith only [m.Jp true z,m.Jp false z]
  have le:=integral_mono_ae ((ij true).add (ij false)) maj cost
  change (∫z,m.Jsum z ∂μ)≤ ∫z,C*h^3*productEnvelope z^3 ∂μ at le
  rw [integral_const_mul] at le
  exact ⟨ij,le.trans_eq (by ring),ii,bb₁,bb₂⟩
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_integrated_cost
