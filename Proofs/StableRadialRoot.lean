import RadialAcceptance
import CompactSmoothGerm
open Real Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments
variable {S:Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

def radialRoot (C:ℝ)(q:S×ℝ→ℝ)(w:S):ℝ:=sInf {t:ℝ|t∈Icc 0 C ∧ q (w,t)≤t}

/-- The finite-z radial endpoint appearing in the genuine Gaussian indicator:
a unique crossing, with a single jointly smooth root. At z=0 the
unperturbed radius is independent of the physical numerator. -/
theorem radial_root_chart (r:ℕ)(one:1≤r)(q:S×ℝ→ℝ)(b:S){c C:ℝ}(cp:0<c)(cu:c<C)
    (base:∀t,q (b,t)=c)(reg:∀t∈Icc 0 C,ContDiffAt ℝ r q (b,t))
    (cap:∀ᶠ w:S in 𝓝 b,∀t:ℝ,C<t → q (w,t)≤C):
    ContDiffAt ℝ r (radialRoot C q) b ∧ radialRoot C q b=c ∧
    ∀ᶠ w:S in 𝓝 b, 0<radialRoot C q w ∧ radialRoot C q w<C ∧
      ∀t:ℝ,0<t → (t≤q (w,t) ↔ t≤radialRoot C q w):=by
  let L:=fun w:S×ℝ=>(fderiv ℝ q w) (0,1)
  have hder (w:S)(t:ℝ)(sq:ContDiffAt ℝ r q (w,t)):HasDerivAt (fun u:ℝ=>q (w,u)) (L (w,t)) t:=
    (sq.differentiableAt (by exact_mod_cast one)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const _ w).prodMk (hasDerivAt_id t))
  have Lzero(t:ℝ)(bt:t∈Icc 0 C):L (b,t)=0:=
    (hder b t (reg t bt)).unique ((hasDerivAt_const t c).congr_of_eventuallyEq (Eventually.of_forall base))
  have every:∀ᶠ w:S in 𝓝 b,∀t∈Icc 0 C,ContDiffAt ℝ r q (w,t) ∧ L (w,t)<1:=by
    apply isCompact_Icc.eventually_forall_of_forall_eventually;intro t bt
    have sq:=reg t bt
    have cs:ContDiffAt ℝ 0 L (b,t):=(sq.fderiv_right (m:=0) (by simp;exact_mod_cast one)).clm_apply contDiffAt_const
    exact (sq.eventually (by simp)).and (cs.continuousAt.eventually (Iio_mem_nhds (by rw [Lzero t bt];norm_num)))
  have cc:c∈Icc 0 C:=⟨cp.le,cu.le⟩
  obtain ⟨R,sm,Rb,hR⟩:=implicit_radial_boundary one q b c (c/2) C (base c) (reg c cc)
    (by change L (b,c)≠1;rw [Lzero c cc];norm_num) (half_pos cp) (half_lt_self cp) cu
  have good:∀ᶠ w:S in 𝓝 b,radialRoot C q w=R w ∧ 0<R w ∧ R w<C ∧ ∀t:ℝ,0<t → (t≤q (w,t) ↔ t≤R w):=by
    filter_upwards [every,hR,cap] with w hw h wb
    obtain ⟨eq,lb,ub⟩:=h
    have rp:0<R w:=(half_pos cp).trans lb
    have hRin:R w∈Icc 0 C:=⟨rp.le,ub.le⟩
    let F:=fun t:ℝ=>t-q (w,t)
    have mono:StrictMonoOn F (Icc 0 C):=by
      apply strictMonoOn_of_deriv_pos (convex_Icc ..)
      · intro t bt;exact (continuousAt_id.sub (hder w t (hw t bt).1).continuousAt).continuousWithinAt
      · intro t bt;have ht:=hw t (interior_subset bt)
        rw [show deriv F t=1-L (w,t) from ((hasDerivAt_id t).sub (hder w t ht.1)).deriv]
        linarith [ht.2]
    have zero:F (R w)=0:=sub_eq_zero.mpr eq
    have small(t:ℝ)(bt:t∈Icc 0 C):t≤q (w,t) ↔ t≤R w:=by
      rw [←sub_nonpos];change F t≤0 ↔ t≤R w;rw [←zero];exact mono.le_iff_le bt hRin
    have root:radialRoot C q w=R w:=by
      let M:Set ℝ:={t|t∈Icc 0 C ∧ q (w,t)≤t}
      have mr:R w∈M:=⟨hRin,eq.ge⟩
      have mb:BddBelow M:=⟨0,fun _ h=>h.1.1⟩
      change sInf M=R w
      apply le_antisymm (csInf_le mb mr)
      apply le_csInf ⟨R w,mr⟩;intro t ht
      apply (mono.le_iff_le hRin ht.1).mp;rw [zero];exact sub_nonneg.mpr ht.2
    refine ⟨root,rp,ub,?_⟩;intro t tp
    by_cases tc:t≤C
    · exact small t ⟨tp.le,tc⟩
    · have large:=wb t (not_le.mp tc)
      exact iff_of_false (by linarith) (by linarith)
  have eq:radialRoot C q=ᶠ[𝓝 b]R:=good.mono (fun _ h=>h.1)
  refine ⟨sm.congr_of_eventuallyEq eq,eq.eq_of_nhds.trans Rb,?_⟩
  filter_upwards [good] with w hw;simp only [hw.1];exact hw.2
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.radial_root_chart
