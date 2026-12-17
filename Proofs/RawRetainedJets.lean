import RawQuadraticJets
import RawOmittedGaussian
open Real Set Filter
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open EmpiricalCalibration CubeTensorMoments
variable {E:Type*}[NormedAddCommGroup E][NormedSpace ℝ E]

def cubicOp (u v:E)(f:E→ℝ)(z:E):ℝ:=
  wordD [u,u,u] f z/6+(wordD [u,v] f z+wordD [v,u] f z)/2
def quarticOp (u v:E)(f:E→ℝ)(z:E):ℝ:=
  wordD [u,u,u,u] f z/24+(wordD [u,u,v] f z+wordD [u,v,u] f z+wordD [v,u,u] f z)/6+wordD [v,v] f z/2

private theorem cubic_op_smooth (u v:E){f:E→ℝ}(sf:ContDiff ℝ 6 f):ContDiff ℝ 3 (cubicOp u v f):=by
  have d(w:List E)(le:w.length≤3):ContDiff ℝ 3 (wordD w f):=word_smooth w (sf.of_le (by exact_mod_cast (show 3+w.length≤6 by omega)))
  exact ((d [u,u,u] (by simp)).div_const _).add (((d [u,v] (by simp)).add (d [v,u] (by simp))).div_const _)

theorem pair_physical_jet {f:E→ℝ}(sf:ContDiff ℝ 6 f)(z u v a b:E):
    rowCoefficient 3 3 (fun w=>f (quadraticLine (quadraticLine z u v w.1) a b w.2))=cubicOp u v (cubicOp a b f) z:=by
  let C:=cubicOp a b f
  have cf:ContDiff ℝ 3 C:=cubic_op_smooth a b sf
  have low(x:ℝ):partialY 3 (fun w=>f (quadraticLine (quadraticLine z u v w.1) a b w.2)) (x,0)=
      6*C (quadraticLine z u v x):=by
    have k:=quadratic_cubic_exact (sf.of_le (by decide)) (quadraticLine z u v x) a b
    change _/6=C (quadraticLine z u v x) at k
    change iteratedDeriv 3 _ 0=_;linarith only [k]
  have gs:ContDiff ℝ 3 (quadraticLine z u v):=by
    unfold quadraticLine;exact (contDiff_const.add (contDiff_id.smul contDiff_const)).add ((contDiff_id.pow 2).smul contDiff_const)
  unfold rowCoefficient;simp_rw [low]
  have hder:=iteratedDeriv_const_mul (f:=fun x=>C (quadraticLine z u v x)) ((cf.comp gs).contDiffAt (x:=0)) (6:ℝ)
  rw [hder]
  have h:=quadratic_cubic_exact cf z u v
  change _/6=cubicOp u v C z at h
  norm_num [Nat.factorial] at *;linarith only [h]

theorem single_physical_jet {f:E→ℝ}(sf:ContDiff ℝ 4 f)(z u v a b:E):
    rowCoefficient 4 0 (fun w=>f (quadraticLine (quadraticLine z u v w.1) a b w.2))=quarticOp u v f z:=by
  simpa [rowCoefficient,partialY,Nat.factorial,quadraticLine,quarticOp] using quadratic_quartic_exact sf z u v

open Specification Experiments CubeDensityChart OperatorCylinder
def rowU {p}(x:Vec p):Params p:=Sum.elim x (fun _=>0)
def rowV {p}(s:Vec p):Params p:=Sum.elim (fun _=>0) s
private theorem rowLine {p}(x s y d:Vec p)(w:RowPlane):
    rowSource x s y d w=quadraticLine (quadraticLine 0 (rowU x) (rowV s) w.1) (rowU y) (rowV d) w.2:=by
  ext i;cases i <;> simp [rowSource,quadraticLine,rowU,rowV]

/-- Actual omitted Gaussian cube jets. A single smooth extension G works simultaneously for every
possible retained physical row and for every admissible omission variance. -/
theorem omitted_true_jets {p}[NeZero p](A H:Mat p)(iv:H*(A*A.transpose)=1)(dh:0<H.det){r:ℝ}(rp:0<r):
    ∃G:Params p→ℝ,ContDiff ℝ 6 G ∧ G=ᶠ[𝓝 0]gaussianBoundary A (EmpiricalCube.cube r) ∧
    ∀{c:ℝ},0<c→∀x s y d:Vec p,(∀i,0≤s i)→(∀i,0≤d i)→
      rowCoefficient 4 0 (rawRemainingMass A r c x s y d)=c⁻¹^4*quarticOp (rowU x) (rowV s) G 0 ∧
      rowCoefficient 3 3 (rawRemainingMass A r c x s y d)=c⁻¹^6*cubicOp (rowU x) (rowV s) (cubicOp (rowU y) (rowV d) G) 0:=by
  let F:=gaussianBoundary A (EmpiricalCube.cube r)
  let K:=fun v:Params p=>rawChart (((H:Entries p),r),v)
  have sk:ContDiffAt ℝ 6 K 0:=(raw_chart_smooth 6 (((H:Entries p),r),0) dh (by simp)).comp 0 (contDiff_const.prodMk contDiff_id).contDiffAt
  have ev:K=ᶠ[𝓝 0]F:=by
    have h:∀ᶠ v:Params p in 𝓝 0,∀i:Fin p,0<1+v (.inr i):=Filter.eventually_all.mpr (fun i=>(continuous_const.add (continuous_apply (.inr i:Slot p))).continuousAt.eventually (Ioi_mem_nhds (by simp)))
    filter_upwards [h] with v vp
    exact (true_raw_mark A H iv dh rp [] v vp).symm
  obtain ⟨G,sg,agree⟩:=global_germ (sk.congr_of_eventuallyEq ev.symm)
  refine ⟨G,sg,agree,?_⟩;intro c cp x s y d sp dp
  let Z:=rowSource x s y d
  have C:Continuous Z:=by
    apply continuous_pi;intro a;cases a <;> simp [Z,rowSource] <;> fun_prop
  have z0:Z 0=0:=by ext a;cases a <;> simp [Z,rowSource]
  have e:(fun w=>G (Z w))=ᶠ[𝓝 0](fun w=>F (Z w)):=by
    exact (show Tendsto Z (𝓝 0) (𝓝 0) by simpa only [z0] using (C.continuousAt (x:=0)).tendsto).eventually agree
  have lookup(i j:ℕ):rowCoefficient i j (fun w=>F (Z w))=
      rowCoefficient i j (fun w=>G (quadraticLine (quadraticLine 0 (rowU x) (rowV s) w.1) (rowU y) (rowV d) w.2)):=by
    rw [←coefficient_congr _ _ e];simp_rw [Z,rowLine]
  rw [raw_omission_coeff A H iv dh rp cp x s y d sp dp 4 0,raw_omission_coeff A H iv dh rp cp x s y d sp dp 3 3]
  change _*_*rowCoefficient _ _ (fun w=>F (Z w))=_ ∧ _*_*rowCoefficient _ _ (fun w=>F (Z w))=_
  rw [lookup,lookup,single_physical_jet (sg.of_le (by decide)),pair_physical_jet sg]
  constructor <;> ring

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.omitted_true_jets
