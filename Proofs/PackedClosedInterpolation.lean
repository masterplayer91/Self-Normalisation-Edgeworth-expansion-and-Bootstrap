import PackedGaussianMajority
import QuarticObservedSubfaces
import SmoothEmpiricalRate
open MeasureTheory Real Set Finset Filter
open scoped NNReal BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.GaussianReference
open Experiments Specification EmpiricalOrdinary EmpiricalOrdinary.AnyBand
open EmpiricalGaussian CubeDensityChart BootstrapInterpolation EmpiricalReservoir EmpiricalCalibration EmpiricalEndpoint
open PolynomialBandShift (Frame)
variable {Θ:Type}[NormedAddCommGroup Θ][NormedSpace ℝ Θ][FiniteDimensional ℝ Θ][CompleteSpace Θ]
variable [MeasurableSpace Θ][BorelSpace Θ]

private theorem regular_mono {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][MeasurableSpace E]
    {r:ℕ}{e d H K:ℝ}{f:Test E}(small:RegularApprox r e H f)(le:e≤d)(hb:H≤K):
    RegularApprox r d K f:=by
  obtain ⟨g,err,sm,bd⟩:=small
  exact ⟨g,fun x=>(err x).trans le,sm,fun i ir x=>(bd i ir x).trans hb⟩

/-- No smoothness assumption on any hybrid sampling law. This constructs the
translated C^r approximation to each of the actual leave-four-out indicator
probabilities, with an error chosen before the parent and the fitted level. -/
theorem packed_mixed_closed {p k}[NeZero k](F:Frame p k 4)(r:ℕ)(rp:1≤r){κ Λ b ρ R:ℝ}
    (kp:0<κ)(lp:0<Λ)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)
    (w:EV k×Θ→Vec p)(wd:ContDiff ℝ (r+1:ℕ) w)(wp:∀x j,0≤w x j)(cut:∀x,R<‖x‖→∀j,w x j=1):
    ∃D H:ℝ,0≤D ∧ 0≤H ∧ ∀ᶠ n:ℕ in atTop,∀P:RowLaw p,standardRows P→localBand F P b ((n:ℝ)^9) ρ→
    ∀A:Mat p,spectrum (A*A.transpose) κ Λ→∀v:EV k,lowGet F v=0→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=positiveCube (faceCoordinates F) (widthOnState F w h t)
    ∀mu:MeasurableSet U,∀j:ℕ,j+4≤n→RegularApprox r (D/(n:ℝ)^6) H
      (mixed (packedLaw F P h) (projectedNormal F h A v) (n-4) j (indicatorTest U mu)):=by
  obtain ⟨D,J,d0,j0,obs⟩:=object_cube_regular F r rp bp r0 r1 w wd wp cut
  obtain ⟨K,k0,ref⟩:=packed_gaussian_cube_majority F r rp kp lp w wd wp cut
  refine ⟨D,max J K,d0,j0.trans (le_max_left ..),?_⟩
  filter_upwards [obs,ref,eventually_ge_atTop (8:ℕ)] with n job jref n8
  intro P std lc A sp v zv t h U mu j js
  apply regular_mixed_of_pure_blocks (packedLaw F P h) (projectedNormal F h A v) (indicatorTest U mu) _ _ j js
  · intro m ml mn;exact regular_mono (job m (by omega) (by omega) P std lc t) le_rfl (le_max_left ..)
  · intro m ml mn;exact regular_mono (jref m (by omega) (by omega) A sp v zv t mu) (by positivity) (le_max_right ..)

/-- Non-asymptotic price of the four-defect remainder before the signed
coefficients are collected. Applies to the actual closed-cube interpolation,
with constants independent of the fitted parent, level and sample size. -/
theorem packed_closed_sixth_replacement {p k}[NeZero k](F:Frame p k 4){κ Λ b ρ R:ℝ}
    (kp:0<κ)(lp:0<Λ)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)
    (w:EV k×Θ→Vec p)(wd:ContDiff ℝ 13 w)(wp:∀x j,0≤w x j)(cut:∀x,R<‖x‖→∀j,w x j=1):
    ∃D H:ℝ,0≤D ∧ 0≤H ∧ ∀ᶠ n:ℕ in atTop,∀P:RowLaw p,standardRows P→localBand F P b ((n:ℝ)^9) ρ→
    ∀A:Mat p,spectrum (A*A.transpose) κ Λ→∀v:EV k,lowGet F v=0→∀t:Θ,
    let h:=(sqrt (n:ℝ))⁻¹
    let U:=positiveCube (faceCoordinates F) (widthOnState F w h t)
    let Q:=packedLaw F P h
    let G:=projectedNormal F h A v
    ∀mu:MeasurableSet U,∀{Ω:Type}[MeasurableSpace Ω](ν:Measure Ω)[IsProbabilityMeasure ν]
    (marks:Marks Ω (EV k)),MeasMarks marks→ν.map (marks.r true)=Q→ν.map (marks.r false)=G→MatchedPrimitives ν marks→
    (∀a,Integrable (marks.J a) ν)→∀W:Ω→ℝ,(∀x,0≤W x)→(∀i:ℕ,i≤6→Integrable (fun x=>W x^i) ν)→
    ∀C:ℝ,(∫y,marks.Jsum y ∂ν)≤(C*(∫y,W y^3 ∂ν))*h^3→∀x:EV k,
    |(Measure.pi (fun _:Fin n=>Q)).real {y|x+∑i,y i∈U}-
      ∑j∈range 4,(n.choose j:ℝ)*((step G)^[n-j] ((defect Q G)^[j] (indicatorTest U mu))).value x|
       ≤ (16*D+(H*C^4)*(∫y,W y^2 ∂ν)^3*(∫y,W y^6 ∂ν))/(n:ℝ)^2:=by
  obtain ⟨D,H,d0,h0,reg⟩:=packed_mixed_closed F 12 (by decide) kp lp bp r0 r1 w wd wp cut
  refine ⟨D,H,d0,h0,?_⟩
  filter_upwards [reg,eventually_ge_atTop (4:ℕ)] with n use nn
  intro P std lc A sp v zv t h U Q G mu Ω _ ν _ m me map1 map2 mt ij W wp wi C cost x
  have np:0<(n:ℝ):=by exact_mod_cast (by omega:0<n)
  have sc:(n:ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le];exact mul_inv_cancel₀ np.ne'
  exact sixth_moment_smooth_event ν m me Q G map1 map2 mt ij W wp wi n nn U mu x d0 h0 sc cost (use P std lc A sp v zv t mu)
end SelfNormalized.GaussianReference
#print axioms SelfNormalized.GaussianReference.packed_closed_sixth_replacement
