import UniformPositiveFit
import PopulationRawRankSymbol
open MeasureTheory Real Set Filter
open scoped ContDiff Topology Matrix
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeDensityChart EmpiricalGaussian EmpiricalCube
open EmpiricalPrice (spectralClass spectralClass_compact factorOf gram_factorOf ps_of_spectrum)

/-- One globally regular scalar Gaussian quantile for the full compact
central spectral class. Its value is uniformly separated from zero and from
the fixed cap. It agrees on an open neighborhood, so all local jets agree.
The derivative order is chosen before the Gaussian or fitted law. -/
theorem global_scatter_quantile {p:ℕ}[NeZero p](r:ℕ){κ K η B:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η):
    ∃(q:Entries p×ℝ→ℝ)(O:Set (Entries p×ℝ))(c C R:ℝ), 0<c ∧ 0<C ∧
      IsOpen O ∧ spectralClass p κ K η B⊆O ∧ EqOn q (scatterRadius p) O ∧
      ContDiff ℝ (r+1:ℕ) q ∧ (∀s,c≤q s ∧ q s<C) ∧ (∀s,R<‖s‖→q s=1) ∧
      ∀s∈spectralClass p κ K η B,q=ᶠ[𝓝 s]scatterRadius p:=by
  let S:=spectralClass p κ K η B
  have raw(s:Entries p×ℝ)(hs:s∈S):0<scatterRadius p s ∧ ContDiffAt ℝ (r+1:ℕ) (scatterRadius p) s:=by
    let R:=Matrix.of s.1
    have sy:R.transpose=R:=by ext i j;exact hs.2.2.1 j i
    let A:=factorOf R
    have fac:A*A.transpose=R:=gram_factorOf R (ps_of_spectrum R sy kp.le hs.2.2.2.2)
    have dg(i):(A*A.transpose) i i=1:=by rw [fac];exact hs.2.2.2.1 i
    have sp:spectrum (A*A.transpose) κ K:=fac ▸ hs.2.2.2.2
    have z:=gram_correlation_chart kp Kp ep hs.2.1 A dg sp
    rw [fac] at z
    exact ⟨z.2.2.2.2.1.symm ▸ z.2.2.2.1,z.2.2.2.2.2 (r+1)⟩
  let f:=fun s:Entries p×ℝ=>fun _:Fin 1=>scatterRadius p s
  obtain ⟨g,O,c,A,R,op,inc,eq,cp,gd,bd,cut⟩:=positive_fit_extension S (spectralClass_compact ..) r f
    (fun s hs=>contDiffAt_pi.mpr (fun _=>(raw s hs).2)) (fun s hs _=>(raw s hs).1)
  let q:=fun s:Entries p×ℝ=>g s 0
  have eqO:EqOn q (scatterRadius p) O:=fun s hs=>congrFun (eq hs) 0
  refine ⟨q,O,c,1+|A|,R,cp,by positivity,op,inc,eqO,(contDiff_apply ℝ ℝ (0:Fin 1)).comp gd,?_,fun s hs=>cut s hs 0,?_⟩
  · intro s;exact ⟨(bd s 0).1,lt_of_le_of_lt (bd s 0).2 (by linarith only [le_abs_self A])⟩
  · intro s hs;filter_upwards [op.mem_nhds (inc hs)] with t ht;exact eqO ht
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.global_scatter_quantile
