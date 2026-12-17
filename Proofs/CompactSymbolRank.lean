import TensorCoefficientRank
import FittedSymbolNormalization
open MeasureTheory Real Set Finset Filter
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Experiments Specification CubeTensorMoments CubeDensityChart

private theorem compact_level_jet {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]
    (K:Set (E×ℝ))(kc:IsCompact K)(f:E×ℝ→ℝ)(sm:∀x∈K,ContDiffAt ℝ 1 f x):
    ∃H:ℝ,0≤H ∧ ∀(R:E)(η:ℝ),(∀a∈Icc (η/2) (1-η/2),(R,a)∈K)→LevelJetBound (fun a=>f (R,a)) η H:=by
  obtain ⟨A,ha⟩:=kc.exists_bound_of_continuousOn (f:=f) (fun s hs=>(sm s hs).continuousAt.continuousWithinAt)
  have cd(s)(hs:s∈K):ContDiffAt ℝ 0 (fderiv ℝ f) s:=(sm s hs).fderiv_right (by norm_num)
  obtain ⟨B,hb⟩:=kc.exists_bound_of_continuousOn (f:=fderiv ℝ f) (fun s hs=>(cd s hs).continuousAt.continuousWithinAt)
  let H:=max 0 (max A B)
  have aL:A≤H:=(le_max_left ..).trans (le_max_right ..)
  have bL:B≤H:=(le_max_right ..).trans (le_max_right ..)
  refine ⟨H,le_max_left ..,?_⟩
  intro R η r
  have d(x:ℝ)(hx:x∈Icc (η/2) (1-η/2)):HasDerivAt (fun y=>f (R,y)) ((fderiv ℝ f (R,x)) (0,1)) x:=
    ((sm _ (r x hx)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt x ((hasDerivAt_const x R).prodMk (hasDerivAt_id x))
  refine ⟨fun t ht=>(ha _ (r t ht)).trans aL,fun t ht=>(d t ht).differentiableAt,?_⟩
  intro t ht;rw [(d t ht).deriv]
  have y:‖((0:E),(1:ℝ))‖=1:=by simp [Prod.norm_def]
  exact ((fderiv ℝ f (R,t)).le_opNorm (0,1)).trans (by rw [y,mul_one];exact (hb _ (r t ht)).trans bL)

private theorem LevelJetBound.enlarge {f:ℝ→ℝ}{η u v:ℝ}(b:LevelJetBound f η u)(le:u≤v):LevelJetBound f η v:=
  ⟨fun x hx=>(b.values x hx).trans le,b.diff,fun x hx=>(b.derivs x hx).trans le⟩

/-- Smoothness of the finite tensor coefficients on the actual compact
correlation/level class supplies a single uniform scaled rank chart for every
admissible row law and every sample size. -/
theorem compact_family_rank (p:ℕ)[NeZero p](K:Set (Entries p×ℝ))(kc:IsCompact K)
    (c:Family0 p)(k:Family4 p)(g:Family33 p)
    (c₁:∀s∈K,ContDiffAt ℝ 1 c s)(k₁:∀i,∀s∈K,ContDiffAt ℝ 1 (fun u=>k u i) s)
    (g₁:∀i j,∀s∈K,ContDiffAt ℝ 1 (fun u=>g u i j) s):
    ∃C:ℝ,0<C ∧ ∀(P:RowLaw p)(n:ℕ)[NeZero n]{M η:ℝ},0≤M→standardRows P→momentBound P 6 M→
      (∀a∈Icc (η/2) (1-η/2),(correl P,a)∈K)→
      ScaledRankChart (fun a=>familySymbol c k g P a/(n:ℝ)) η (C*sqrt (ratePrice n M)):=by
  obtain ⟨A,ap,ca⟩:=compact_level_jet K kc c c₁
  choose B bp kb using fun i=>compact_level_jet K kc (fun u=>k u i) (k₁ i)
  choose G gp gb using fun (ij:Slots p 3×Slots p 3)=>compact_level_jet K kc (fun u=>g u ij.1 ij.2) (g₁ ij.1 ij.2)
  let H:=1+A+(∑i,B i)+(∑ij,G ij)
  have sB:0≤∑i,B i:=sum_nonneg (fun i _=>bp i)
  have sG:0≤∑i,G i:=sum_nonneg (fun i _=>gp i)
  have h:0<H:=by dsimp [H];linarith
  refine ⟨tensorRankConstant p H,by unfold tensorRankConstant;positivity,?_⟩
  intro P n _ M η mp st mom inc
  apply tensor_coefficient_rank P mp h.le st mom
  · exact (ca _ _ inc).enlarge (by dsimp [H];linarith)
  · intro i;have ub:=single_le_sum (f:=B) (fun i _=>bp i) (mem_univ i)
    exact (kb i _ _ inc).enlarge (by dsimp [H];linarith)
  · intro i j;have ub:=single_le_sum (f:=G) (fun t _=>gp t) (mem_univ (i,j))
    exact (gb (i,j) _ _ inc).enlarge (by dsimp [H];linarith)
end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.compact_family_rank
