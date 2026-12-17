import QuarticPhysicalChart
open Real MeasureTheory Finset Set Filter Metric
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalOrdinary.AnyBand

/-- A compact fitted class admits a uniform smooth, globally positive width.
Outside one bounded set the width is exactly one. Finite spatial jets of the
nonconstant part therefore remain bounded for all translations. -/
theorem positive_fit_extension {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]
    [FiniteDimensional ℝ E]{p:ℕ}(K:Set E)(hk:IsCompact K)(r:ℕ)(f:E→Vec p)
    (reg:∀x∈K,ContDiffAt ℝ (r+1:ℕ) f x)(pos:∀x∈K,∀j,0<f x j):
    ∃(g:E→Vec p)(V:Set E)(c C R:ℝ),IsOpen V ∧ K⊆V ∧ EqOn g f V ∧
      0<c ∧ ContDiff ℝ (r+1:ℕ) g ∧ (∀x j,c≤g x j ∧ g x j≤C) ∧
      (∀x,R<‖x‖→∀j,g x j=1):=by
  let l:=fun x:E=>fun j:Fin p=>log (f x j)
  have sm:∀x∈K,ContDiffAt ℝ (r+1:ℕ) l x:=by
    intro x hx;apply contDiffAt_pi.mpr;intro j
    exact (((contDiff_apply ℝ ℝ j).contDiffAt.comp x (reg x hx)).log (pos x hx j).ne')
  obtain ⟨v,U,L,M,R,d,op,sub,eqv,sv,_,_,_,bound,cut,_⟩:=compact_physical_fit (E:=E) (V:=Vec p) K hk r l sm
  let S: Set E:={x|∀j,0<f x j}
  let V:=U∩interior S
  let g:=fun x:E=>fun j:Fin p=>exp (v x j)
  have incl:K⊆V:=by
    intro x hx;refine ⟨sub hx,mem_interior_iff_mem_nhds.mpr ?_⟩
    have ev(j):∀ᶠ y in 𝓝 x,0<f y j:=
      ((((contDiff_apply ℝ ℝ j).contDiffAt.comp x (reg x hx)).continuousAt).tendsto.eventually (Ioi_mem_nhds (pos x hx j)))
    exact eventually_all.mpr ev
  refine ⟨g,V,exp (-M),exp M,R,op.inter isOpen_interior,incl,?_,exp_pos _,?_,?_,?_⟩
  · intro x hx;funext j;change exp (v x j)=_;rw [eqv hx.1]
    exact exp_log ((interior_subset hx.2) j)
  · apply contDiff_pi.mpr;intro j;exact (((contDiff_apply ℝ ℝ j).comp sv).exp)
  · intro x j
    have b:|v x j|≤M:=(norm_le_pi_norm (v x) j).trans (bound x)
    exact ⟨exp_le_exp.mpr (abs_le.mp b).1,exp_le_exp.mpr (abs_le.mp b).2⟩
  · intro x xr j;change exp (v x j)=1;rw [cut x xr];simp

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.positive_fit_extension
