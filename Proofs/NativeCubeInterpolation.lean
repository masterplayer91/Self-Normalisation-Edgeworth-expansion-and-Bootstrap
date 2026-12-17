import SmoothRadialExperiment
import ParentSignedCalibration
open Real Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
variable {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
variable [MeasurableSpace S][BorelSpace S]

def fittedRegion {p:ℕ}(fit:S×Vec p→ℝ)(C:ℝ)(s:S):Set (Vec p):=
  {y|‖y‖≤min C (fit (s,y))}

/-- Finite-z Gaussian reference regularity on the original cube indicator.
The continuation fit is formed on the observed numerator vector itself; only
the central value is independent of that vector. No regularity of the
fitted-indicator probability is assumed. -/
theorem native_cube_smooth (p r:ℕ)(r1:1≤r)(fit:S×Vec (p+1)→ℝ)(fme:Measurable fit)
    (density:Vec (p+1)×S→ℝ)(dme:∀s,Continuous (fun y=>density (y,s)))(b:S){c C:ℝ}
    (cp:0<c)(cC:c<C)(base:∀y,fit (b,y)=c)(fs:∀y∈closedBall 0 C,ContDiffAt ℝ r fit (b,y))
    (ds:∀y,ContDiffAt ℝ r density (y,b)):
    ContDiffAt ℝ r (fun s=>∫v in fittedRegion fit C s,density (v,s)) b:=by
  let q:=fun w:(S×Vec (p+1))×ℝ=>min C (fit (w.1.1,w.2 • w.1.2))
  have dom(s:S):MeasurableSet (fittedRegion fit C s):=
    measurableSet_le measurable_norm (measurable_const.min (fme.comp (measurable_const.prodMk measurable_id)))
  apply radial_experiment_smooth p r r1 q b (fittedRegion fit C) density C
  · intro v vu; exact ⟨c,cp,cC,fun t=>by simp [q,base,min_eq_right cC.le]⟩
  · intro v vu t ht
    have n:‖v‖=1:=mem_sphere_zero_iff_norm.mp vu
    have bound:t • v∈closedBall 0 C:=by rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,n,mul_one];exact ht.2
    let w: (S×Vec (p+1))×ℝ:=((b,v),t)
    let φ:=fun u:(S×Vec (p+1))×ℝ=>(u.1.1,u.2 • u.1.2)
    have ps:ContDiff ℝ r φ:=(contDiff_fst.comp contDiff_fst).prodMk (contDiff_snd.smul (contDiff_snd.comp contDiff_fst))
    have sm:=ContDiffAt.comp (g:=fit) (f:=φ) w (fs _ bound) ps.contDiffAt
    have val:(fit ∘ φ) w=c:=base _
    apply sm.congr_of_eventuallyEq
    have near:=sm.continuousAt.eventually (Iio_mem_nhds (val ▸ cC))
    filter_upwards [near] with z hz;exact min_eq_right hz.le
  · intro v _;exact Eventually.of_forall (fun w t _=>min_le_left ..)
  · exact ds
  · exact fun s=>(dme s).measurable
  · exact dom
  · intro s
    apply ((dme s).continuousOn.integrableOn_compact (isCompact_closedBall (0:Vec (p+1)) C)).mono_set
    exact fun y h=>mem_closedBall_zero_iff.mpr (h.trans (min_le_left ..))
  · intro s u t tp
    change (‖t • u.1‖≤min C (fit (s,t • u.1))) ↔ t≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos tp,mem_sphere_zero_iff_norm.mp u.2,mul_one]
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.native_cube_smooth
