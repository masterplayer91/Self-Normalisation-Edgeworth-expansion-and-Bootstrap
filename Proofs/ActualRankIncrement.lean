import SmoothRankIncrement
import UniformScatterCube
import ShiftedCubeDensity
open MeasureTheory Real Set Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalGaussian EmpiricalCube CubeTensorMoments
abbrev Plane:=ℝ×ℝ

/-- Gaussian probability with the fitted raw scatter and perturbing level,
at the zero omission-variance parameter. The physical Gaussian precision
and numerator shift are allowed to vary jointly with the two marked rows. -/
def fittedReference (p:ℕ)(H:Plane→Entries p)(v:Plane→Vec p)(S:Plane→Entries p)(a:ℝ)(w:Plane×ℝ):ℝ:=
  normalized p ((H w.1,v w.1),scatterRadius p (S w.1,a+w.2))

theorem gaussian_germ (p r:ℕ)(A:Mat (p+1))(H:Plane→Entries (p+1))(v:Plane→Vec (p+1))(S:Plane→Entries (p+1))
    (sh:ContDiffAt ℝ ((r+1):ℕ) H 0)(sv:ContDiffAt ℝ ((r+1):ℕ) v 0)(ss:ContDiffAt ℝ ((r+1):ℕ) S 0)
    (vo:v 0=0)(pos:∀i,0<S 0 i i)(cov:A*A.transpose=Matrix.of (corrEntries (S 0)))
    (iv:Matrix.of (H 0)*(A*A.transpose)=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(al:η<a)(au:a<1-η)
    (sp:EmpiricalGaussian.spectrum (A*A.transpose) κ K):
    ∃V:Plane×ℝ→ℝ, ContDiff ℝ r V ∧ V (0,0)=1 ∧
      ∀ᶠ w:Plane×ℝ in 𝓝 (0,0),fittedReference (p+1) H v S a w - fittedReference (p+1) H v S a (w.1,0)=w.2*V w:=by
  let F:=fittedReference (p+1) H v S a
  have dt:0<(Matrix.of (H 0)).det:=by
    have d:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at d
    apply lt_of_not_ge;intro non
    have nn:=mul_nonpos_of_nonpos_of_nonneg non (mul_self_nonneg A.det);rw [d] at nn;norm_num at nn
  have se:=scatter_smooth_gaussian p (r+1) (by omega) A (S 0) pos cov kp Kp ep (ep.trans al) au.le sp
  have tc:ContDiffAt ℝ ((r+1):ℕ) (fun w:Plane×ℝ=>scatterRadius (p+1) (S w.1,a+w.2)) (0,0):=by
    have base:ContDiffAt ℝ ((r+1):ℕ) (scatterRadius (p+1)) (S 0,a+0):=by simpa using se.1
    exact ContDiffAt.comp (g:=scatterRadius (p+1)) (f:=fun w:Plane×ℝ=>(S w.1,a+w.2)) ((0,0):Plane×ℝ) base ((ss.comp ((0,0):Plane×ℝ) contDiffAt_fst).prodMk (contDiffAt_const.add contDiffAt_snd))
  have st:ContDiffAt ℝ ((r+1):ℕ) F (0,0):=
    (normalized_smooth (r+1) ((H 0,v 0),scatterRadius (p+1) (S 0,a+0)) dt).comp
      ((0,0):Plane×ℝ) (((sh.comp ((0,0):Plane×ℝ) contDiffAt_fst).prodMk (sv.comp ((0,0):Plane×ℝ) contDiffAt_fst)).prodMk tc)
  have dg(i:Fin (p+1)):(A*A.transpose) i i=1:=by
    rw [cov];simp only [corrEntries,standardized,Matrix.of_apply];rw [←sq,sq_sqrt (pos i).le,div_self (pos i).ne']
  have ge: (fun t:ℝ=>F (0,t))=ᶠ[𝓝 0] (fun t=>a+t):=by
    have tr:ContinuousAt (fun t:ℝ=>a+t) 0:=continuous_const.continuousAt.add continuousAt_id
    have hv:=tr.eventually (Ioo_mem_nhds (by simpa using al : η<a+0) (by simpa using au : a+0<1-η))
    filter_upwards [hv] with t ht
    have at0:0<a+t:=ep.trans ht.1
    have rad:scatterRadius (p+1) (S 0,a+t)=factorRadius A (a+t):=
      (scatter_smooth_gaussian p 1 (by decide) A _ pos cov kp Kp ep at0 ht.2.le sp).2
    change normalized (p+1) ((H 0,v 0),scatterRadius (p+1) (S 0,a+t))=_
    rw [vo,rad]
    change normalized (p+1) ((Matrix.of (H 0),0), factorRadius A (a+t))=_
    rw [←diagonal_cube_chart A _ iv (positive_factor_radius p A dg ep at0 ht.2.le),←radius_is_diagonal]
    exact (gaussian_cube_level A dg ep at0 ht.2.le).2.2.2
  have idD:HasDerivAt (fun t:ℝ=>F (0,t)) 1 0:=((hasDerivAt_id 0).const_add a).congr_of_eventuallyEq ge
  have line:HasDerivAt (fun t:ℝ=>((0:Plane),t)) (0,1) 0:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
  have dF:= (st.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line
  obtain ⟨V,reg,V0,loc⟩:=local_rank_increment F st
  exact ⟨V,reg,V0.trans (dF.unique idD),loc⟩
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.gaussian_germ
