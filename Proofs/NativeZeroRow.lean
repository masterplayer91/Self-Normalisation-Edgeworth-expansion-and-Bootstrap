import RankRetainedEndpoint
import RetainedChartJets
import UniformBaselinePrice
import MovingRankBaseline
import FrozenWidthRectangle
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Classical Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart CubeTensorMoments EmpiricalOrdinary EmpiricalReservoir EmpiricalCube EmpiricalGaussian
open BootstrapInterpolation GaussianReference ProjectedSandwich
open PolynomialBandShift (Frame)

theorem zero_native_field {p k:ℕ}[NeZero p](F:Frame p k 4){K:Set (Entries p×ℝ)}(kc:IsCompact K)
    {O:Set (EV k×ℝ×ℝ)}(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (q c:Family0 p)(k4:Family4 p)(g:Family33 p)(w:EV k×ℝ×ℝ→Vec p)(wm:Measurable w){C M:ℝ}
    (cap:2*M≤C)(wb:∀x i,w x i≤M)(agree:EqOn w (fun y=>qcalibratedWidth q c k4 g (packedChart F y)) O):
    ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A H:Mat p)(a:ℝ),(A*A.transpose,a)∈K→
      (∀i,(A*A.transpose) i i=1)→H*(A*A.transpose)=1→A*A.transpose=correl P→
      let h:=(sqrt (n:ℝ))⁻¹;let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,a))
      ∀mu:MeasurableSet U,
        ((step (projectedNormal F h A (referenceScatter F P h)))^[n] (indicatorTest U mu)).value 0
        =referenceOrdinate 0 (A*A.transpose) H q a C (fun S=>c (S,a)) (fun S=>k4 (S,a)) (fun S=>g (S,a)) (((h^2,0),0),0):=by
  filter_upwards [native_deleted_germ (m:=0) F K kc O op inc q c k4 g w wm C M cap wb agree] with n effect
  intro P A H a sa dg iv fac h U mu
  have t:=(effect A H a sa dg iv 0 0 (fun _=>false) mu).eq_of_nhds
  rw [reference_scatter_eq F P A h fac]
  simpa only [Nat.sub_zero,Finset.univ_eq_empty,Finset.sum_empty,retained_zero_chart] using t

/-- The zero-omission frozen column equals the true Gaussian cube mass at
every radius r and every z. The identity includes the degenerate radius
zero and empty negative-radius cubes. -/
theorem frozen_zero_mass {p:ℕ}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1)(dg:∀i,(A*A.transpose) i i=1)
    (r C z:ℝ)(cap:r≤C):
    referenceOrdinate 0 (A*A.transpose) H Prod.snd r C 0 0 0 (((z,0),0),0)=radiusCDF A r:=by
  let R:Entries p:=A*A.transpose
  rw [zero_row_rank z R H dg]
  let U: Set (Vec p):={y|‖y‖≤r}
  have seteq:fittedRegion (physicalFit Prod.snd r 0 0 0) C (bareAxes R z)=U:=by
    ext y
    simp [fittedRegion,physicalFit,levelOffset,CubeTensorMoments.lin,CubeTensorMoments.bil,U,min_eq_right cap]
  rw [seteq,←factor_kernel_integral A H iv U (measurableSet_le measurable_norm measurable_const)]
  rw [radius_is_diagonal]
  unfold diagonalCdf
  congr 1;ext y;change ‖y‖≤r ↔ ∀j,|y j|≤r
  exact pi_norm_le_iff_of_nonempty _

theorem zero_frozen_reference {p k:ℕ}[NeZero p](F:Frame p k 4){K:Set (Entries p×ℝ)}(kc:IsCompact K)
    {O:Set (EV k×ℝ×ℝ)}(op:IsOpen O)(inc:∀e∈K,(packedScatter F e.1,(0:ℝ),e.2)∈O)
    (w:EV k×ℝ×ℝ→Vec p)(wm:Measurable w){C M:ℝ}(cap:2*M≤C)(wb:∀x i,w x i≤M)
    (agree:EqOn w (fun y=>rawFrozenFamily (packedChart F y)) O):
    ∀ᶠ n:ℕ in atTop,∀(P:RowLaw p)(A H:Mat p)(r:ℝ),(A*A.transpose,r)∈K→ r ≤ C →
      (∀i,(A*A.transpose) i i=1)→H*(A*A.transpose)=1→A*A.transpose=correl P→
      let h:=(sqrt (n:ℝ))⁻¹;let U:=positiveCube (faceCoordinates F) (widthOnState F w h (h,r))
      ∀mu:MeasurableSet U,((step (projectedNormal F h A (referenceScatter F P h)))^[n] (indicatorTest U mu)).value 0=radiusCDF A r:=by
  filter_upwards [zero_native_field F kc op inc Prod.snd 0 0 0 w wm cap wb agree] with n effect
  intro P A H r sa rc dg iv fac h U mu
  exact (effect P A H r sa dg iv fac mu).trans (frozen_zero_mass A H iv dg r C (h^2) rc)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.frozen_zero_mass
#print axioms SelfNormalized.EmpiricalPrepivot.zero_frozen_reference
