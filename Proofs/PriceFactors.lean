import GaussianHolderIBP
import CorrelatedGaussian
import GaussianBiasContraction
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Matrix Topology
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open GrowingGaussian Specification
abbrev M (p:ℕ):=Matrix (Fin p) (Fin p) ℝ
def bump {p:ℕ}(a:Fin p→ℕ)(i:Fin p):Fin p→ℕ:=Function.update a i (a i+1)
def env {p:ℕ}(a:Fin p→ℕ):ℝ:=∏i,derivMajorant (a i)
theorem env_pos {p:ℕ}(a:Fin p→ℕ):0≤env a:=Finset.prod_nonneg (fun i _=>integral_nonneg (fun _=>abs_nonneg _))
theorem prod_cont {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ):
    Continuous (derivProduct I a):=by
  unfold derivProduct;apply continuous_finset_prod;intro i _
  exact (continuous_iff_continuousAt.2 (fun t=>(gd_deriv (hi i) (a i) t).continuousAt)).comp (continuous_apply i)

theorem bump_prod {p:ℕ}(I:Fin p→Set ℝ)(a:Fin p→ℕ)(i:Fin p)(z:Fin p→ℝ):
  derivProduct I (bump a i) z=
    (∏j∈Finset.univ.erase i,gd (I j) (a j) (z j))*gd (I i) (a i+1) (z i):=by
  unfold derivProduct;rw [←Finset.prod_erase_mul _ _ (Finset.mem_univ i)];congr 1
  · apply Finset.prod_congr rfl;intro j hj;simp [bump,(Finset.mem_erase.mp hj).1]
  · simp [bump]

/-- Actual derivative along an arbitrary path of translations of an isotropic
Gaussian rectangle. The entries of the derivative tensor are genuine iterated
derivatives of the univariate Gaussian interval probabilities. -/
theorem marked_path {p:ℕ}(I:Fin p→Set ℝ)(hi:∀i,MeasurableSet (I i))(a:Fin p→ℕ)
    (X:ℝ→Fin p→ℝ)(v:Fin p→ℝ)(t:ℝ)(h:∀i,HasDerivAt (fun s=>X s i) (v i) t):
    HasDerivAt (fun s=>derivProduct I a (X s)) (∑i,v i*derivProduct I (bump a i) (X t)) t:=by
  let g:=fun i s=>gd (I i) (a i) (X s i)
  let d:=fun i=>gd (I i) (a i+1) (X t i)*v i
  have H:HasDerivAt (fun s=>∏i,g i s) (∑i,(∏j∈Finset.univ.erase i,g j t)*d i) t:=
    HasDerivAt.finset_prod (fun i _=>(gd_deriv (hi i) (a i) _).comp t (h i))
  convert H using 1
  apply Finset.sum_congr rfl;intro i _
  rw [bump_prod];dsimp [g,d];ring

theorem coord_L1 {p:ℕ}(j:Fin p):Integrable (fun x:Vec p=>x j) (ShiftedInversion.freq p):=by
  have s:Integrable (fun x:ℝ=>x^2) (gaussianReal 0 1):=by
    by_contra h
    have f:=integral_undef h
    have g:=PositiveScalar.normal_moment_24.1
    change (∫x:ℝ,x^2 ∂gaussianReal 0 1)=1 at g
    linarith
  have one:Integrable (fun x:ℝ=>x) (gaussianReal 0 1):=
    ((memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr s).integrable (by norm_num)
  exact ((PositiveScalar.eval_preserve PositiveScalar.normalRef j).integrable_comp one.aestronglyMeasurable).2 one

theorem row_L1 {p:ℕ}(B:M p)(i:Fin p):Integrable (fun x:Vec p=>B.mulVec x i) (ShiftedInversion.freq p):=
  by unfold Matrix.mulVec dotProduct;exact integrable_finset_sum _ (fun j _=>(coord_L1 j).const_mul (B i j))

theorem insert_line {p:ℕ}(A:M (p+1))(k:Fin (p+1))(r:Vec p)(u:Vec (p+1))(s:ℝ)(i:Fin (p+1)):
    HasDerivAt (fun v=>u i+A.mulVec (k.insertNth v r) i) (A i k) s:=by
  have e(v:ℝ):A.mulVec (k.insertNth v r) i=A i k*v+∑j:Fin p,A i (k.succAbove j)*r j:=by
    unfold Matrix.mulVec dotProduct;rw [Fin.sum_univ_succAbove _ k];simp
  simp_rw [e]
  simpa using ((((hasDerivAt_id s).const_mul (A i k)).add_const (∑j:Fin p,A i (k.succAbove j)*r j)).const_add (u i))

end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.marked_path
