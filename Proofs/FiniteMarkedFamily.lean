import FiniteCubeProbability
import UniformRowOmission
open Real Filter Set MeasureTheory Metric Function Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Common chart for the zero-, one-, and two-row reference experiments.
The Gaussian numerator mean and covariance may depend on the removed
rows; only the artificial row amplitudes vanish at the origin. -/
theorem finite_fitted_family (p r:ℕ)(r1:1≤r)(R:Entries (p+1))(pos:∀i,0<R i i)
    (a:ℝ)(q:Entries (p+1)×ℝ→ℝ)(k0:Entries (p+1)→ℝ)(k:Fourth (p+1))(g:Paired (p+1))
    (qm:Measurable q)(s0:Measurable k0)(sk:∀c,Measurable (fun S=>k S c))(sg:∀c d,Measurable (fun S=>g S c d))
    (qr:ContDiffAt ℝ r q (R,a))(r0:ContDiffAt ℝ r k0 R)
    (rk:∀c,ContDiffAt ℝ r (fun S=>k S c) R)(rg:∀c d,ContDiffAt ℝ r (fun S=>g S c d) R)
    {C:ℝ}(qp:0<q (R,a))(qc:q (R,a)<C)(b:E)(marks:E→Axes (p+1))(mm:Measurable marks)
    (mb:marks b=baseAxes R)(mr:ContDiffAt ℝ r marks b)
    (density:Vec (p+1)×E→ℝ)(ds:∀w,Continuous (fun y=>density (y,w)))(db:∀y,ContDiffAt ℝ r density (y,b)):
    ContDiffAt ℝ r (fun w=>∫y in fittedRegion (physicalFit q a k0 k g) C (marks w),density (y,w)) b:=by
  obtain ⟨sm,om⟩:=levels_measurable k0 k g s0 sk sg
  let F:=physicalFit q a k0 k g
  have m:Measurable F:=qm.comp (sm.prodMk (measurable_const.add om))
  let fit:=fun w:E×Vec (p+1)=>F (marks w.1,w.2)
  apply native_cube_smooth p r r1 fit (m.comp ((mm.comp measurable_fst).prodMk measurable_snd)) density ds b qp qc
  · intro x;simp [fit,F,mb,physicalFit,offset_base,(marks_at_base R x).1]
  · intro x _
    have s:ContDiffAt ℝ r (fun w=>(covMark w,a+levelOffset k0 k g w)) (baseAxes R,x):=
      (marks_regular r R pos x).1.prodMk (contDiffAt_const.add (offset_regular r R pos k0 k g r0 rk rg x))
    have v:(covMark (baseAxes R,x),a+levelOffset k0 k g (baseAxes R,x))=(R,a):=by simp [(marks_at_base R x).1,offset_base]
    have sF:ContDiffAt ℝ r F (marks b,x):=by rw [mb];exact (v ▸ qr).comp (baseAxes R,x) s
    exact ContDiffAt.comp (g:=F) (f:=fun w:E×Vec (p+1)=>(marks w.1,w.2)) (b,x) sF ((mr.comp (b,x) contDiffAt_fst).prodMk contDiffAt_snd)
  · exact db
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.finite_fitted_family
