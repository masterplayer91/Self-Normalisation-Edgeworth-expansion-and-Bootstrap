import UniformFittedPrices
import PhysicalBaselineContrast
open Real Filter Set MeasureTheory Metric Function Finset Matrix
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

/-- A compact family of physical Gaussian responses, including all fitted
scatter matrices, precisions and nominal levels in the chosen model. -/
theorem uniform_baseline_price {p:ℕ}{κ Λ η:ℝ}(kp:0<κ)(Lp:0<Λ)(ep:0<η)(C:ℝ)
    (q c:FisherState (p+1)→ℝ)(k:FisherState (p+1)→Tensor (p+1) 4)(g:FisherState (p+1)→Slots (p+1) 3→Slots (p+1) 3→ℝ)
    (K:Set (Nuisance (p+1)))(hK:IsCompact K)
    (diag:∀e∈K,∀u,e.1 u u=1)(data:∀e∈K,∃A:Mat (p+1),A*A.transpose=Matrix.of e.1 ∧ (Matrix.of e.2.1)*(A*A.transpose)=1 ∧ spectrum (A*A.transpose) κ Λ)
    (lvl:∀e∈K,η<e.2.2 ∧ e.2.2<1-η)(qp:∀e∈K,0<q (e.1,e.2.2))(cap:∀e∈K,q (e.1,e.2.2)<C)
    (ge:∀e∈K,q=ᶠ[𝓝 (e.1,e.2.2)] scatterRadius (p+1))
    (qr:ContDiff ℝ 2 q)(cr:ContDiff ℝ 2 c)(kr:∀u,ContDiff ℝ 2 (fun s=>k s u))(gr:∀u v,ContDiff ℝ 2 (fun s=>g s u v)):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀e∈K,
      |parentContrast 0 C q c k g e (((z,0),0),0)-z*c (e.1,e.2.2)|≤L*z^2:=by
  let F:=fun u:Nuisance (p+1)×ℝ=>parentContrast 0 C q c k g u.1 (((u.2,0),0),0)
  let v:=fun u:Nuisance (p+1)×ℝ=>((((u.2,u.1,(0:PairRow (p+1))),0),0):ParamPath (p+1))
  have vg:ContDiff ℝ 2 v:=((contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_const).prodMk contDiff_const
  apply uniform_centered_tangent K hK F (fun e=>c (e.1,e.2.2))
  · intro e he
    obtain ⟨A,eq,iv,sp⟩:=data e he
    have hd:0<Matrix.det e.2.1:=by
      have fl:=congrArg Matrix.det iv
      simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at fl
      change Matrix.det e.2.1*(A.det*A.det)=1 at fl
      apply lt_of_not_ge;intro n
      linarith only [mul_nonpos_of_nonpos_of_nonneg n (mul_self_nonneg A.det),fl]
    have f:=joint_reference_regular 2 (by decide) 0 C q c k g e 0 (diag _ he) hd (qp _ he) (cap _ he)
      qr.continuous cr.continuous (fun i=>(kr i).continuous) (fun i j=>(gr i j).continuous)
      qr.contDiffAt cr.contDiffAt (fun i=>(kr i).contDiffAt) (fun i j=>(gr i j).contDiffAt)
    have z:=joint_reference_regular 2 (by decide) 0 C q (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) e 0
      (diag _ he) hd (qp _ he) (cap _ he) qr.continuous continuous_const (fun _=>continuous_const)
      (fun _ _=>continuous_const) qr.contDiffAt contDiffAt_const (fun _=>contDiffAt_const) (fun _ _=>contDiffAt_const)
    exact (f.sub z).comp (e,0) vg.contDiffAt
  · intro e he
    obtain ⟨A,eq,iv,sp⟩:=data e he
    have de:∀i,(A*A.transpose) i i=1:=fun i=>by rw [eq];exact diag e he i
    have a:=e.2.2
    let ar:=fun S:Entries (p+1)=>(S,e.2.2)
    have v:ContDiff ℝ 2 ar:=contDiff_id.prodMk contDiff_const
    have G: q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),e.2.2)] scatterRadius (p+1):=by rw [eq];exact ge e he
    have cq:q (A*A.transpose,e.2.2)<C:=by rw [eq];exact cap e he
    have raw:=pointwise_baseline_contrast A (Matrix.of e.2.1) iv de kp Lp ep (lvl e he).1 (lvl e he).2 sp C q
      (fun S=>c (ar S)) (fun S=>k (ar S)) (fun S=>g (ar S)) qr (cr.comp v) (fun i=>(kr i).comp v) (fun i j=>(gr i j).comp v) cq G
    rw [eq] at raw
    exact raw

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_baseline_price
