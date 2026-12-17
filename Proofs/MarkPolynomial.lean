import DataSymbol
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Algebra.Polynomial.BigOperators
section
open Complex Polynomial MeasureTheory Filter Metric
open scoped BigOperators Topology ContDiff
noncomputable section
namespace SelfNormalized.OperatorCylinder
open SelfNormalized.ProjectionDisk

/-- The analytic displacement of a Studentized coordinate on the covariance contour. -/
def rootDisplacement (v : ℂ) := (1+v)^((2:ℂ)⁻¹)-1
private theorem hroot {z:ℂ} (hz:‖z‖<1) : AnalyticAt ℂ rootDisplacement z := by
  apply DifferentiableOn.analyticAt _ (isOpen_ball.mem_nhds (by simpa using hz : z∈ball 0 1))
  intro x hx
  unfold rootDisplacement
  exact (((differentiableAt_id.const_add 1).cpow_const
    (Complex.mem_slitPlane_of_norm_lt_one (by simpa using hx))).sub_const 1).differentiableWithinAt

private theorem root_restrict (x:ℝ) (hx:|x|<1) : (rootDisplacement x).im=0 := by
  have h:=Complex.ofReal_cpow (x:=1+x) (by linarith [(abs_lt.mp hx).1] : 0≤1+x) (1/2)
  rw [←Real.sqrt_eq_rpow] at h
  have eq : rootDisplacement (x:ℂ)=((Real.sqrt (1+x)-1:ℝ):ℂ) := by
    unfold rootDisplacement
    push_cast at h ⊢
    convert congrArg (fun z:ℂ=>z-1) h.symm using 1;norm_num
  rw [eq];rfl

/-- Reality of the scalar coefficients follows by differentiating along real
increments inside the disk of the same holomorphic square-root branch. -/
private theorem root_jet_real (d : ℕ) (x : ℝ) (hx : |x|<1) :
    (iteratedDeriv d rootDisplacement (x:ℂ)).im=0 := by
  have hol (j:ℕ) (z:ℂ) (hz:‖z‖<1) : AnalyticAt ℂ (iteratedDeriv j rootDisplacement) z := by
    induction j with
    | zero => simpa using hroot hz
    | succ j ih => rw [iteratedDeriv_succ];exact ih.deriv
  induction d generalizing x with
  | zero => simpa using root_restrict x hx
  | succ j ih =>
    have hj := (hol j (x:ℂ) (by simpa using hx)).differentiableAt.hasDerivAt.comp_ofReal
    have ju := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hj
    have eg : (fun y:ℝ => (iteratedDeriv j rootDisplacement (y:ℂ)).im) =ᶠ[𝓝 x] fun _=>0 := by
      filter_upwards [_root_.continuous_abs.continuousAt.eventually_lt continuousAt_const hx] with y hy
      exact ih y hy
    have z : deriv (fun y:ℝ => (iteratedDeriv j rootDisplacement (y:ℂ)).im) x=0 := by
      rw [eg.deriv_eq];simp
    rw [iteratedDeriv_succ]
    exact ju.deriv.symm.trans z

/-- A genuine polynomial over the reals for every derivative of a
single square-root mark, with no dependence on an expansion truncation. -/
def markShape (d:ℕ) : Polynomial ℝ :=
  ∑ c : OrderedFinpartition d,
    Polynomial.C (∏ j, (iteratedDeriv (c.partSize j) rootDisplacement 0).re) *
      (-Polynomial.X)^c.length

theorem markShape_degree (d:ℕ) : (markShape d).natDegree ≤ d := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro c _
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  apply (Polynomial.natDegree_pow_le_of_le c.length (show (-Polynomial.X : Polynomial ℝ).natDegree ≤ 1 by simp)).trans
  simpa using c.length_le

theorem markShape_eval (d:ℕ) (v:ℂ) :
    iteratedDeriv d (unitMark v) 0 = (markShape d).eval₂ (algebraMap ℝ ℂ) v := by
  let f := fun z:ℂ=>Complex.exp (-v*z)
  have e : unitMark v=f ∘ rootDisplacement := rfl
  have hg : ContDiffAt ℂ d f (rootDisplacement 0) := by
    have hd : Differentiable ℂ f := by dsimp [f];fun_prop
    exact (hd.analyticAt _).contDiffAt
  have hh : ContDiffAt ℂ d rootDisplacement 0 := (hroot (z:=0) (by simp)).contDiffAt
  rw [e, iteratedDeriv_scomp_eq_sum_orderedFinpartition hg hh le_rfl]
  simp only [markShape,Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul,Polynomial.eval₂_pow,
    Polynomial.eval₂_C,Polynomial.eval₂_neg,Polynomial.eval₂_X]
  apply Finset.sum_congr rfl;intro c _
  have zero : rootDisplacement 0=0 := by simp [rootDisplacement]
  rw [zero,exp_linear_iterate]; simp only [mul_zero,Complex.exp_zero,mul_one,smul_eq_mul]
  apply congrArg (fun t:ℂ=>t*(-v)^c.length)
  simp only [algebraMap.coe_prod]
  apply Finset.prod_congr rfl
  intro j _
  apply Complex.ext
  · rfl
  · simpa only [Complex.ofReal_im] using root_jet_real (c.partSize j) 0 (by norm_num)
end SelfNormalized.OperatorCylinder
end
end
