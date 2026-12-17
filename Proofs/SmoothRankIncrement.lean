import CompactGaussianIntegral
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
open MeasureTheory Real Set Filter Metric
open scoped ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeTensorMoments

variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem global_germ {r:ℕ}{x:E}{f:E→ℝ}(sf:ContDiffAt ℝ r f x):
    ∃g:E→ℝ, ContDiff ℝ r g ∧ g=ᶠ[𝓝 x] f:=by
  obtain ⟨ε,hε,hball⟩:=Metric.mem_nhds_iff.mp (sf.eventually (by simp))
  let b:ContDiffBump x:=⟨ε/4,ε/2,by linarith,by linarith⟩
  refine ⟨fun y=>b y*f y,contDiff_iff_contDiffAt.mpr (fun y=>?_),?_⟩
  · by_cases h:dist y x<ε
    · exact b.contDiffAt.mul (hball h)
    · have a:ε/2<dist y x:=by linarith [not_lt.mp h]
      have t:∀ᶠ z:E in 𝓝 y,ε/2<dist z x:=(continuous_id.dist continuous_const).continuousAt.eventually (Ioi_mem_nhds a)
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [t] with z hz;rw [b.zero_of_le_dist hz.le,zero_mul]
  · filter_upwards [b.eventuallyEq_one] with z hz;change b z=1 at hz;rw [hz,one_mul]

/-- Finite-smooth division of a fitted level change by its increment at a
base point. Its value at zero is the derivative of the *actual* Gaussian
rank at that level. All parameter directions may vary simultaneously. -/
theorem local_rank_increment {r:ℕ}(F:E×ℝ→ℝ)(sf:ContDiffAt ℝ ((r+1):ℕ) F (0,0)):
    ∃V:E×ℝ→ℝ,ContDiff ℝ r V ∧ V (0,0)=(fderiv ℝ F (0,0)) (0,1) ∧
      ∀ᶠ w:E×ℝ in 𝓝 (0,0),F w-F (w.1,0)=w.2*V w:=by
  obtain ⟨G,sG,GF⟩:=global_germ sf
  let D:=fun w:E×ℝ=>(fderiv ℝ G w) (0,1)
  have sd:ContDiff ℝ r D:=(sG.fderiv_right (by simp)).clm_apply contDiff_const
  let V:=fun w:E×ℝ=>∫t in Icc (0:ℝ) 1,D (w.1,t*w.2)
  let I:=fun q:ℝ×(E×ℝ)=>D (q.2.1,q.1*q.2.2)
  have si:ContDiff ℝ r I:=sd.comp ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_fst.mul (contDiff_snd.comp contDiff_snd)))
  have sv:ContDiff ℝ r V:=compact_parametric volume _ isCompact_Icc r I si
  have hzero:V (0,0)=D (0,0):=by simp [V,Real.volume_real_Icc_of_le zero_le_one]
  have five:=GF.fderiv_eq (𝕜:=ℝ)
  have rhs(w:E×ℝ):G w-G (w.1,0)=w.2*V w:=by
    let A:=fun t:ℝ=>(w.1,t*w.2)
    have da(t:ℝ):HasDerivAt A (0,w.2) t:=(hasDerivAt_const _ _).prodMk (by simpa using (hasDerivAt_id t).mul_const w.2)
    have d(t:ℝ):HasDerivAt (fun s:ℝ=>G (A s)) (w.2 * D (A t)) t:=by
      have e: (0,w.2) = w.2 • ((0,1):E×ℝ):=by simp
      have dg:=(sG.differentiable (by simp) (A t)).hasFDerivAt.comp_hasDerivAt t (da t)
      convert dg using 1
      rw [e,map_smul];rfl
    have fg:=intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=0) (b:=1) (fun t _=>d t)
      ((continuous_const.mul (sd.continuous.comp (continuous_const.prodMk (continuous_id.mul continuous_const)))).intervalIntegrable 0 1)
    dsimp only [A] at fg
    rw [one_mul,zero_mul,intervalIntegral.integral_of_le zero_le_one,←integral_Icc_eq_integral_Ioc,integral_const_mul] at fg
    exact fg.symm
  refine ⟨V,sv,?_,?_⟩
  · rw [hzero];exact congrArg (fun l:(E×ℝ)→L[ℝ]ℝ=>l (0,1)) five
  · have tr:Tendsto (fun w:E×ℝ=>(w.1,(0:ℝ))) (𝓝 (0,0)) (𝓝 (0,0)):=(continuous_fst.prodMk continuous_const).continuousAt.tendsto
    filter_upwards [GF,tr.eventually GF] with w h₁ h₂
    rw [←h₁,←h₂];exact rhs w
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.local_rank_increment
