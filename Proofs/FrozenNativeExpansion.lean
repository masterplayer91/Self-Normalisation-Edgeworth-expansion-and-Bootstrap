import FrozenWidthRectangle
import NativePhysicalExpansion
open MeasureTheory Real Set Filter Finset
open scoped BigOperators ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalOrdinary EmpiricalGaussian GaussianReference BootstrapInterpolation EmpiricalReservoir EmpiricalPrepivot EmpiricalCube
open PolynomialBandShift (Frame)

/-- The genuine raw rectangle probability minus its actual four retained
Gaussian replacement terms. The neighborhood, continuation, maximal width,
and error constant are chosen before n, P, Gaussian factor, or central level. -/
theorem frozen_native_expansion {p k:ℕ}[NeZero p][NeZero k](F:Frame p k 4){D κ K b ρ η:ℝ}
    (dp:0<D)(kp:0<κ)(Kp:0<K)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(ep:0<η):
    let S:=frozenRadiusClass p κ K η
    ∃(w:EV k×(ℝ×ℝ)→Vec p)(O:Set (EV k×(ℝ×ℝ)))(J R C:ℝ),0<C ∧
      IsOpen O ∧ (∀s∈S,(packedScatter F s.1,(0:ℝ),s.2)∈O) ∧ EqOn w (fun x=>rawFrozenFamily (packedChart F x)) O ∧
      ContDiff ℝ 13 w ∧ (∀x i,0<w x i ∧ w x i≤J) ∧ (∀x,R<‖x‖→∀i,w x i=1) ∧
      ∀ᶠ n:ℕ in atTop,∀[NeZero n](P:RowLaw p){M:ℝ},0≤M→standardRows P→momentBound P 6 M→
      spectralBounds P κ K→localBand F P b ((n:ℝ)^9) ρ→(∀ᵐx ∂(P:Measure (Vec p)),‖x‖≤D*sqrt n)→
      ∀A:Mat p,A*A.transpose=correl P→∀a∈Icc η (1-η),
      let t:=factorRadius A a
      let h:=(sqrt (n:ℝ))⁻¹
      let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,t))
      let Q:=packedLaw F P h
      let G:=projectedNormal F h A (referenceScatter F P h)
      ∀mu:MeasurableSet U,|rectangleMass P n (GrowingGaussian.cube t)-
        ∑j∈range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect Q G)^[j] (indicatorTest U mu))).value 0|≤C*(1+M)/(n:ℝ)^2:=by
  intro S
  obtain ⟨kc,dg,rp⟩:=frozen_class_compact (p:=p) kp Kp ep
  obtain ⟨w,O,T,c,J,R,C,tp,cp,Cp,op,inc,eq,wd,wb,cut,rad,domain⟩:=raw_frozen_rectangle F 12 dp S kc dg rp
  have wp(x i):0<w x i:=cp.trans_le (wb x i).1
  obtain ⟨B,bpos,e⟩:=native_physical_expansion F kp Kp bp r0 r1 dp.le w wd (fun x i=>(wp x i).le) cut
  refine ⟨w,O,J,R,C+B,add_pos Cp bpos,op,frozen_anchor_in_domain F kp tp inc rad,eq,wd,fun x i=>⟨wp x i,(wb x i).2⟩,cut,?_⟩
  filter_upwards [domain,e] with n d β
  intro _ P M mp st mom spec gap supp A fac a ac t h U Q G mu
  have d':=d P mp st mom supp A fac t (frozen_factor_mem kp Kp ep ac P st spec A fac)
  have e':=β P mp st mom spec gap supp A fac (h,t) mu 0
  simp only [zero_add] at e'
  exact (abs_sub_le _ _ _).trans ((add_le_add d' e').trans_eq (by ring))
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.frozen_native_expansion
