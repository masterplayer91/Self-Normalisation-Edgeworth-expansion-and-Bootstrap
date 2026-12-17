import SmoothRankIncrement
open Real Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments
variable {E S:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]

/-- A single smooth extension on a neighborhood of an entire compact set of
good parameters, even if no common chart was given in advance. -/
theorem compact_germ (K:Set E)(hk:IsCompact K){f:E→ℝ}(r:ℕ)(reg:∀x∈K,ContDiffAt ℝ r f x):
    ∃(g:E→ℝ)(O:Set E),ContDiff ℝ r g ∧ IsOpen O ∧ K⊆O ∧ EqOn g f O:=by
  classical
  by_cases nk:K.Nonempty
  · let U:= {x:E|ContDiffAt ℝ r f x}
    have uo:IsOpen U:=isOpen_iff_mem_nhds.mpr (fun x hx=>(show ContDiffAt ℝ r f x from hx).eventually (by simp))
    obtain ⟨h,hs,hc,ran⟩:=uo.exists_smooth_support_eq
    obtain ⟨x,xK,minx⟩:=hk.exists_isMinOn nk hc.continuous.continuousOn
    have nn(x:E):0≤h x:=(ran (mem_range_self x)).1
    have positive(x:E)(ux:x∈U):0<h x:=lt_of_le_of_ne (nn x) (Ne.symm (show h x≠0 from (by rwa [←hs] at ux : x∈support h)))
    have xp:=positive x (reg x xK)
    let b:ContDiffBump (0:ℝ):=⟨h x/4,h x/2,by linarith,by linarith⟩
    let w:=fun y:E=>1-b (h y)
    have sw:ContDiff ℝ r w:=contDiff_const.sub (b.contDiff.comp (hc.of_le (by exact_mod_cast (le_top:(r:ℕ∞)≤⊤))))
    let O:={y:E|h x/2<h y}
    have ho:IsOpen O:=isOpen_lt continuous_const hc.continuous
    have sub:K⊆O:=fun z hz=>(half_lt_self xp).trans_le (minx hz)
    refine ⟨fun y=>w y*f y,O,contDiff_iff_contDiffAt.mpr (fun z=>?_),ho,sub,?_⟩
    · by_cases zu:z∈U
      · exact sw.contDiffAt.mul (show ContDiffAt ℝ r f z from zu)
      · have zz:h z=0:=by rw [←hs] at zu;simpa only [Function.mem_support,not_not] using zu
        have ce:∀ᶠ t:ℝ in 𝓝 (h z),b t=1:=by rw [zz];exact b.eventuallyEq_one
        have eq:∀ᶠ y:E in 𝓝 z,b (h y)=1:=hc.continuous.continuousAt.tendsto.eventually ce
        apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
        filter_upwards [eq] with y e;simp [w,e]
    · intro z hz
      have eq:b (h z)=0:=b.zero_of_le_dist (by rw [Real.dist_0_eq_abs,abs_of_nonneg (nn z)];exact hz.le)
      simp [w,eq]
  · exact ⟨fun _=>0,∅,contDiff_const,isOpen_empty,by rw [Set.not_nonempty_iff_eq_empty.mp nk],
      Set.eqOn_empty _ _⟩

/-- Parametric integration needs smoothness only at the physical base values
on the compact integration domain. -/
theorem local_compact_integral [MeasurableSpace E][BorelSpace E](μ:Measure E)[IsLocallyFiniteMeasure μ]
    (K:Set E)(hk:IsCompact K)(f:E×S→ℝ)(r:ℕ)(s:S)(reg:∀x∈K,ContDiffAt ℝ r f (x,s)):
    ContDiffAt ℝ r (fun t=>∫x in K,f (x,t) ∂μ) s:=by
  let L:=K×ˢ({s}:Set S)
  obtain ⟨g,O,sg,oO,sub,eq⟩:=compact_germ L (hk.prod isCompact_singleton) r
    (by rintro ⟨x,t⟩ ⟨hx,ht⟩;have h:t=s:=ht;subst t;exact reg x hx)
  obtain ⟨U,V,_,vO,kU,sV,UV⟩:=generalized_tube_lemma hk (isCompact_singleton (x:=s)) oO sub
  apply (compact_parametric μ K hk r g sg).contDiffAt.congr_of_eventuallyEq
  filter_upwards [vO.mem_nhds (sV (mem_singleton _))] with t ht
  apply setIntegral_congr_fun hk.measurableSet;intro x hx;exact (eq (UV ⟨kU hx,ht⟩)).symm
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.local_compact_integral
