import StableRadialRoot
open Real Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
variable {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

def angularMeasure (p:ℕ):Measure (Vec p):=(volume:Measure (Vec p)).toSphere.map Subtype.val

theorem angular_integral (p:ℕ)(f:Vec p→ℝ):
    (∫u:Angle p,f u.1 ∂(volume:Measure (Vec p)).toSphere)=∫x in sphere (0:Vec p) 1,f x ∂angularMeasure p:=by
  unfold angularMeasure
  rw [(MeasurableEmbedding.subtype_coe Metric.isClosed_sphere.measurableSet).setIntegral_map]
  simp only [Subtype.coe_preimage_self,Measure.restrict_univ]

/-- Smoothness of a genuine, unsmoothed Gaussian moving-region integral
under local finite smoothness of the *defining fitted radius*. The cutoff
may depend on the Gaussian numerator direction and magnitude. -/
theorem radial_experiment_smooth (p r:ℕ)(r1:1≤r)(q:(S×Vec (p+1))×ℝ→ℝ)(b:S)
    (D:S→Set (Vec (p+1)))(density:Vec (p+1)×S→ℝ)(C:ℝ)
    (cq:∀(v:Vec (p+1)),v∈sphere 0 1 →∃c:ℝ,0<c ∧ c<C ∧ ∀t:ℝ,q ((b,v),t)=c)
    (qreg:∀(v:Vec (p+1)),v∈sphere 0 1 →∀t∈Icc 0 C,ContDiffAt ℝ r q ((b,v),t))
    (cap:∀(v:Vec (p+1)),v∈sphere 0 1 →∀ᶠ w:S×Vec (p+1) in 𝓝 (b,v),∀t:ℝ,C<t→q (w,t)≤C)
    (ds:∀v:Vec (p+1),ContDiffAt ℝ r density (v,b))
    (md:∀s:S,Measurable (fun v=>density (v,s)))(dm:∀s,MeasurableSet (D s))
    (di:∀s,IntegrableOn (fun v=>density (v,s)) (D s))
    (cut:∀s:S,∀(u:Angle (p+1))(t:ℝ),0<t→(t • u.1∈D s ↔ t≤q ((s,u.1),t))):
    ContDiffAt ℝ r (fun s=>∫v in D s,density (v,s)) b:=by
  let T:=radialRoot C q
  let U:=sphere (0:Vec (p+1)) 1
  have uc:IsCompact U:=isCompact_sphere ..
  have rt(v:Vec (p+1))(vu:v∈U):ContDiffAt ℝ r T (b,v) ∧
      ∀ᶠ w:S×Vec (p+1) in 𝓝 (b,v),0<T w ∧ T w<C ∧ ∀t:ℝ,0<t→(t≤q (w,t) ↔ t≤T w):=by
    obtain ⟨c,c0,cC,cb⟩:=cq v vu
    have h:=radial_root_chart r r1 q (b,v) c0 cC cb (qreg v vu) (cap v vu)
    exact ⟨h.1,h.2.2⟩
  let F:=fun w:ℝ×(Vec (p+1)×S)=> T (w.2.2,w.2.1)^(p+1)*w.1^p*
      density ((T (w.2.2,w.2.1)*w.1) • w.2.1,w.2.2)
  let J:=fun w:Vec (p+1)×S=> ∫t in Icc (0:ℝ) 1,F (t,w)
  have jsm(v:Vec (p+1))(vu:v∈U):ContDiffAt ℝ r J (v,b):=by
    apply local_compact_integral volume _ isCompact_Icc F r (v,b)
    intro t _
    let pt:ℝ×(Vec (p+1)×S):=(t,v,b)
    have ev:ContDiffAt ℝ r (fun w:ℝ×(Vec (p+1)×S)=>T (w.2.2,w.2.1)) pt:=
      ContDiffAt.comp (g:=T) (f:=fun w:ℝ×(Vec (p+1)×S)=>(w.2.2,w.2.1)) pt (rt v vu).1 ((contDiffAt_snd.comp pt contDiffAt_snd).prodMk (contDiffAt_fst.comp pt contDiffAt_snd))
    have ec:ContDiffAt ℝ r (fun w:ℝ×(Vec (p+1)×S)=>((T (w.2.2,w.2.1)*w.1) • w.2.1,w.2.2)) pt:=
      ((ev.mul contDiffAt_fst).smul (contDiffAt_fst.comp pt contDiffAt_snd)).prodMk (contDiffAt_snd.comp pt contDiffAt_snd)
    exact (((ev.pow _).mul (contDiffAt_fst.pow _)).mul ((ds _).comp pt ec))
  letI:IsFiniteMeasure (angularMeasure (p+1)):=by unfold angularMeasure;infer_instance
  have sm:ContDiffAt ℝ r (fun s=>∫v in U,J (v,s) ∂angularMeasure (p+1)) b:=
    local_compact_integral _ U uc J r b jsm
  have pass:∀ᶠ s:S in 𝓝 b,∀v∈U,0<T (s,v) ∧ T (s,v)<C ∧ ∀t:ℝ,0<t→(t≤q ((s,v),t) ↔ t≤T (s,v)):=
    uc.eventually_forall_of_forall_eventually (fun v vu=>(rt v vu).2)
  apply sm.congr_of_eventuallyEq
  filter_upwards [pass] with s hs
  rw [fitted_ray_formula p (D s) (fun u=>T (s,u.1)) (fun u=>(hs u.1 u.2).1)
    (fun u t tp=>(cut s u t tp).trans ((hs u.1 u.2).2.2 t tp))
    (fun v=>density (v,s)) (md s) (dm s) (di s)]
  exact angular_integral (p+1) (fun u=>J (u,s))
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.radial_experiment_smooth
