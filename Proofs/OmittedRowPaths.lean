import Mathlib.RingTheory.Finiteness.Prod
import PathPolynomials
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
set_option maxHeartbeats 380000

set_option maxRecDepth 2300
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
theorem reference_ordinate_regular (p r:ℕ)(r1:1≤r)(j:ℝ)(R H:Entries (p+1))(diag:∀i,R i i=1)(hd:0<Matrix.det H)
    (a C:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qm:Measurable q)(s0:Measurable k0)(sk:∀c,Measurable (fun S=>k S c))(sg:∀c d,Measurable (fun S=>g S c d))
    (qr:ContDiffAt ℝ r q (R,a))(r0:ContDiffAt ℝ r k0 R)
    (rk:∀c,ContDiffAt ℝ r (fun S=>k S c) R)(rg:∀c d,ContDiffAt ℝ r (fun S=>g S c d) R)
    (qp:0<q (R,a))(qc:q (R,a)<C)(xy:PairRow (p+1)):
    ContDiffAt ℝ r (referenceOrdinate j R H q a C k0 k g) (anchor xy):=by
  letI : MeasurableSpace (PathDomain (p+1)):=borel _
  letI : BorelSpace (PathDomain (p+1)):=⟨rfl⟩
  have pos(i):0<R i i:=by rw [diag i];norm_num
  have v:=reference_parameter_regular (r:=r) j R H pos xy
  let P:=pathQ j R H
  let m:=pathMean j R
  have hp:0<Matrix.det (P (anchor xy)):=by rw [show P (anchor xy)=H from reference_precision_base j R H diag xy];exact hd
  let D:=fun w:Vec (p+1)×PathDomain (p+1)=>gaussianKernel (P w.2) (m w.2) w.1
  have dv(y:Vec (p+1)):ContDiffAt ℝ r D (y,anchor xy):=kernel_local P m (anchor xy) hp v.1 v.2 y
  have ms:Measurable (totalMark j R):=(marks_polynomial (r:=r) j R).continuous.measurable
  letI : FiniteDimensional ℝ (Tensor (p+1) 3):=FiniteDimensional.finiteDimensional_pi ℝ
  letI : FiniteDimensional ℝ (Tensor (p+1) 4):=FiniteDimensional.finiteDimensional_pi ℝ
  letI : FiniteDimensional ℝ (Tensor (p+1) 3 × Tensor (p+1) 4):=Module.Finite.prod
  letI : FiniteDimensional ℝ (Entries (p+1) × Tensor (p+1) 3 × Tensor (p+1) 4):=Module.Finite.prod
  letI : FiniteDimensional ℝ (RawRow (p+1)):=Module.Finite.prod
  letI : FiniteDimensional ℝ (PairRow (p+1)):=Module.Finite.prod
  letI : FiniteDimensional ℝ (ℝ×PairRow (p+1)):=Module.Finite.prod
  letI : FiniteDimensional ℝ ((ℝ×PairRow (p+1))×ℝ):=Module.Finite.prod
  letI : FiniteDimensional ℝ (PathDomain (p+1)):=Module.Finite.prod
  have dm(w:PathDomain (p+1)):Continuous (fun y=>D (y,w)):=kernel_continuous (P w) (m w)
  have msr : ContDiffAt ℝ r (totalMark j R) (anchor xy):=(marks_polynomial (r:=r) j R).contDiffAt
  have out:=finite_fitted_family (E:=PathDomain (p+1)) p r r1 R pos a q k0 k g qm s0 sk sg qr r0 rk rg qp qc (anchor xy) (totalMark j R) ms
    (anchor_marks j R xy) msr D dm dv
  exact out
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.reference_ordinate_regular
