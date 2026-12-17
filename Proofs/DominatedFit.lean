import CompactSmoothGerm
import UnconditionalFittedRows
open Real Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff NNReal
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand
variable {E V:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E][NormedAddCommGroup V][NormedSpace ℝ V]

/-- Vector-valued continuation of an actual smooth fit near any compact class.
The continuation has bounded support, a verified Lipschitz constant and
a small scale suitable for the fitted moving-face estimate. -/
theorem compact_fit_dominated (K:Set E)(hk:IsCompact K)(r:ℕ)(f:E→V)(reg:∀x∈K,ContDiffAt ℝ (r+1:ℕ) f x):
    ∃(g:E→V)(U:Set E)(L:ℝ≥0)(M R δ:ℝ),IsOpen U ∧ K⊆U ∧ EqOn g f U ∧ ContDiff ℝ (r+1:ℕ) g ∧ LipschitzWith L g ∧
        0≤M ∧ 0<δ ∧ (∀x,‖g x‖≤M) ∧ (∀x,R<‖x‖→g x=0) ∧ δ*((L:ℝ)+M)≤1/2 ∧ (∀x,f x=0→g x=0):=by
  classical
  by_cases nk:K.Nonempty
  · obtain ⟨T,tbound⟩:=hk.exists_bound_of_continuousOn (f:=fun x:E=>x) continuousOn_id
    let R:=max 0 T+1
    let A:={x:E|ContDiffAt ℝ (r+1:ℕ) f x}∩{x:E|‖x‖<R}
    have openA:IsOpen A:=(isOpen_iff_mem_nhds.mpr (fun x (hx:ContDiffAt ℝ (r+1:ℕ) f x)=>hx.eventually (by simp))).inter (isOpen_lt continuous_norm continuous_const)
    have inA:K⊆A:=fun x hx=>⟨reg x hx,lt_of_le_of_lt (tbound x hx) (by dsimp [R];linarith [le_max_right 0 T])⟩
    obtain ⟨h,supp,ch,range⟩:=openA.exists_smooth_support_eq
    obtain ⟨x,xK,minx⟩:=hk.exists_isMinOn nk ch.continuous.continuousOn
    have h0(z:E):0≤h z:=(range (mem_range_self z)).1
    have hpos:0<h x:=lt_of_le_of_ne (h0 x) (Ne.symm (show h x≠0 from (by rw [←Function.mem_support,supp];exact inA xK)))
    let b:ContDiffBump (0:ℝ):=⟨h x/4,h x/2,by linarith,by linarith⟩
    let w:=fun y:E=>1-b (h y)
    let O:={y:E|h x/2<h y}
    let g:=fun y:E=>w y • f y
    have cs:ContDiff ℝ (r+1:ℕ) w:=contDiff_const.sub (b.contDiff.comp (ch.of_le (by exact_mod_cast (le_top:(r+1:ℕ∞)≤⊤))))
    have hg:ContDiff ℝ (r+1:ℕ) g:=by
      apply contDiff_iff_contDiffAt.mpr;intro z
      by_cases zA:z∈A
      · exact cs.contDiffAt.smul zA.1
      · have nz:h z=0:=by rw [←supp] at zA;simpa only [mem_support,not_not] using zA
        have near:∀ᶠ t:ℝ in 𝓝 (h z),b t=1:=by rw [nz];exact b.eventuallyEq_one
        have eq:=ch.continuous.continuousAt.tendsto.eventually near
        apply (contDiffAt_const (c:=(0:V))).congr_of_eventuallyEq
        filter_upwards [eq] with y e;simp [g,w,e]
    have cut(x:E)(out:R<‖x‖):g x=0:=by
      have na:x∉A:=fun q=>lt_asymm out q.2
      rw [←supp] at na
      have nx:h x=0:=by simpa only [mem_support,not_not] using na
      have bz:b 0=1:=b.eventuallyEq_one.eq_of_nhds
      simp [g,w,nx,bz]
    have op:IsOpen O:=isOpen_lt continuous_const ch.continuous
    have incl:K⊆O:=fun z kz=>(half_lt_self hpos).trans_le (minx kz)
    have eq:EqOn g f O:=by
      intro z hz
      have bz:b (h z)=0:=b.zero_of_le_dist (by rw [Real.dist_0_eq_abs,abs_of_nonneg (h0 z)];exact hz.le)
      simp [g,w,bz]
    obtain ⟨M,mB⟩:=(isCompact_closedBall (0:E) R).exists_bound_of_continuousOn hg.continuous.continuousOn
    have lev:1≤(r+1:ℕ):=by omega
    have df:Continuous (fderiv ℝ g):=hg.continuous_fderiv (by exact_mod_cast lev)
    obtain ⟨J,jB⟩:=(isCompact_closedBall (0:E) R).exists_bound_of_continuousOn df.continuousOn
    let L:ℝ≥0:=⟨max 0 J,le_max_left _ _⟩
    have lip:LipschitzWith L g:=by
      apply lipschitzWith_of_nnnorm_fderiv_le (hg.differentiable (by exact_mod_cast lev));intro z
      change ‖fderiv ℝ g z‖≤max 0 J
      by_cases zz:‖z‖≤R
      · exact (jB z (by simpa [Metric.mem_closedBall,dist_eq_norm] using zz)).trans (le_max_right _ _)
      · have es:g=ᶠ[𝓝 z] (fun _=>0):=by
          filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds (lt_of_not_ge zz)] with y hy
          exact cut y hy
        rw [es.fderiv_eq];simp [le_max_left]
    let d:=1/(2*((L:ℝ)+max 0 M+1))
    have den:0<2*((L:ℝ)+max 0 M+1):=by positivity
    refine ⟨g,O,L,max 0 M,R,d,op,incl,eq,hg,lip,le_max_left _ _,one_div_pos.mpr den,?_,cut,?_,fun x hx=>by simp [g,hx]⟩
    · intro z;by_cases zz:‖z‖≤R
      · exact (mB z (by simpa [Metric.mem_closedBall,dist_eq_norm] using zz)).trans (le_max_right _ _)
      · rw [cut z (lt_of_not_ge zz),norm_zero];exact le_max_left _ _
    · dsimp only [d];rw [one_div,inv_mul_eq_div];apply (div_le_iff₀ den).2;linarith
  · refine ⟨fun _=>0,∅,0,0,0,1,isOpen_empty,by rw [Set.not_nonempty_iff_eq_empty.mp nk],Set.eqOn_empty _ _,contDiff_const,?_,by norm_num,by norm_num,by simp,by simp,by norm_num,by simp⟩
    exact LipschitzWith.const _
end SelfNormalized.EmpiricalOrdinary.AnyBand
#print axioms SelfNormalized.EmpiricalOrdinary.AnyBand.compact_fit_dominated
