import RadialFittedCube
import SmoothRankIncrement
open MeasureTheory Set Filter Metric Real
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments CubeTensorMoments

/-- Exact polar reduction of an indicator with a fitted radial boundary
in the maximum norm. No smoothness of the boundary of the unit cube is
needed; the angular measure is the cone measure for this very norm. -/
theorem fitted_ray_formula (p:ℕ)(D:Set (Vec (p+1)))(R:Angle (p+1)→ℝ)(rp:∀u,0<R u)
    (cut:∀(u:Angle (p+1))(r:ℝ),0<r → (r • u.1∈D ↔ r≤R u))
    (dens:Vec (p+1)→ℝ)(md:Measurable dens)(dm:MeasurableSet D)(id:IntegrableOn dens D):
    (∫x in D,dens x) = ∫u:Angle (p+1),(∫v in Icc (0:ℝ) 1,
      (R u)^(p+1)*v^p*dens ((R u*v) • u.1)) ∂(volume:Measure (Vec (p+1))).toSphere:=by
  classical
  let g:=D.indicator dens
  have m:Measurable g:=md.indicator dm
  have ig:Integrable g:=id.integrable_indicator dm
  rw [←integral_indicator dm,full_radial g,integral_prod _ (full_radial_integrable g m ig)]
  apply integral_congr_ae; apply ae_of_all;intro u
  simp only [Nat.add_sub_cancel]
  have eq:(fun w:Rad=>g (w.1 • u.1))=fun w=>if w.1≤R u then dens (w.1 • u.1) else 0:=by
    funext w;simp only [g,Set.indicator_apply,cut u w.1 w.2]
  rw [eq,integral_Icc_eq_integral_Ioc (f:=fun v=>(R u)^(p+1)*v^p*dens ((R u*v) • u.1))] -- reversed just below
  exact endpoint_ray p (R u) (rp u) (fun t=>dens (t • u.1))

variable {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- Fitting a radius r=q(r) can be checked pointwise along each direction.
On a positive shell it agrees locally with the ordinary implicit solution. -/
theorem implicit_radial_boundary {r:ℕ}(r1:1≤r)(q:S×ℝ→ℝ)(b:S)(c eps C:ℝ)(eqb:q (b,c)=c)
    (s:ContDiffAt ℝ r q (b,c))(sl:(fderiv ℝ q (b,c)) (0,1)≠1)
    (ep:0<eps)(lo:eps<c)(hi:c<C):
    ∃radius:S→ℝ, ContDiffAt ℝ r radius b ∧ radius b=c ∧
       ∀ᶠ z:S in 𝓝 b, radius z=q (z,radius z) ∧ eps<radius z ∧ radius z<C:=by
  let f:=fun w:S×ℝ=>w.2-q w
  have sf:ContDiffAt ℝ r f (b,c):=contDiffAt_snd.sub s
  have fd:fderiv ℝ f (b,c)=ContinuousLinearMap.snd ℝ S ℝ - fderiv ℝ q (b,c):=
    ((ContinuousLinearMap.snd ℝ S ℝ).hasFDerivAt.sub (s.differentiableAt (by exact_mod_cast r1)).hasFDerivAt).fderiv
  have gr:(fderiv ℝ f (b,c)) (0,1)≠0:=by simp only [fd,ContinuousLinearMap.sub_apply,ContinuousLinearMap.coe_snd'];exact sub_ne_zero.mpr sl.symm
  obtain ⟨Q,SQ,E,Id,_⟩:=critical_radius_ift f (b,c) r r1 sf gr
  have e:f (b,c)=0:=by simp [f,eqb]
  rw [e] at SQ E Id
  let T:=fun x:S=>(x,(0:ℝ))
  have ts:ContDiff ℝ r T:=contDiff_id.prodMk contDiff_const
  have tr:Tendsto T (𝓝 b) (𝓝 (b,0)):=ts.continuous.continuousAt.tendsto
  have within:∀ᶠ z:S in 𝓝 b,Q (T z)∈Ioo eps C:=
    (SQ.continuousAt.tendsto.comp tr).eventually (Ioo_mem_nhds (E.symm ▸ lo) (E.symm ▸ hi))
  refine ⟨Q ∘ T,SQ.comp b ts.contDiffAt,E,?_⟩
  filter_upwards [tr.eventually Id,within] with z eq h
  exact ⟨sub_eq_zero.mp eq,h⟩
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.fitted_ray_formula
#print axioms SelfNormalized.CubeDensityChart.implicit_radial_boundary
