import CanonicalGaussianRadius
open MeasureTheory Real Metric Set Filter Finset
open scoped ContDiff Topology BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments EmpiricalGaussian EmpiricalCube

/-- Including the covariance factor in a compact parameterization avoids choosing
an eigenbasis (or differentiating a Gaussian square root). -/
abbrev Model (p:ℕ):=Entries p × Entries p × ℝ

def certified (p:ℕ)(l u η B:ℝ):Set (Model p):=
  {s | ‖s‖≤B ∧ η≤s.2.2 ∧ s.2.2≤1-η ∧
    (∀i, ((Matrix.of s.1)*(Matrix.of s.1).transpose) i i=1) ∧
    (Matrix.of s.2.1)*((Matrix.of s.1)*(Matrix.of s.1).transpose)=1 ∧
    (∀x:Vec p,l*OperatorCylinder.qsize x≤GaussianOrthant.bil (Matrix.of s.2.1) x x) ∧
    (∀x:Vec p,GaussianOrthant.bil (Matrix.of s.2.1) x x≤u*OperatorCylinder.qsize x)}

theorem compact_certified (p:ℕ)(l u η B:ℝ):IsCompact (certified p l u η B):=by
  have co(i j:Fin p):Continuous (fun s:Model p=>(Matrix.of s.1*(Matrix.of s.1).transpose) i j):=by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply];fun_prop
  have iv(i j:Fin p):Continuous (fun s:Model p=>(Matrix.of s.2.1*(Matrix.of s.1*(Matrix.of s.1).transpose)) i j):=by
    simp only [Matrix.mul_apply,Matrix.transpose_apply,Matrix.of_apply];fun_prop
  have bi(x:Vec p):Continuous (fun s:Model p=>GaussianOrthant.bil (Matrix.of s.2.1) x x):=by simp only [GaussianOrthant.bil,Matrix.of_apply];fun_prop
  have s0:IsClosed {s:Model p|‖s‖≤B}:=isClosed_le continuous_norm continuous_const
  have s1:IsClosed {s:Model p|η≤s.2.2}:=isClosed_le continuous_const (continuous_snd.comp continuous_snd)
  have s2:IsClosed {s:Model p|s.2.2≤1-η}:=isClosed_le (continuous_snd.comp continuous_snd) continuous_const
  have s3:IsClosed {s:Model p|∀i,(Matrix.of s.1*(Matrix.of s.1).transpose) i i=1}:=by
    rw [setOf_forall]; exact isClosed_iInter (fun i=>isClosed_eq (co i i) continuous_const)
  have s4:IsClosed {s:Model p|Matrix.of s.2.1*(Matrix.of s.1*(Matrix.of s.1).transpose)=1}:=by
    have eq: {s:Model p|Matrix.of s.2.1*(Matrix.of s.1*(Matrix.of s.1).transpose)=1}=
        {s:Model p|∀i j,(Matrix.of s.2.1*(Matrix.of s.1*(Matrix.of s.1).transpose)) i j=(1:Mat p) i j}:=by
      ext s;exact ⟨fun h i j=>congrArg (fun A:Mat p=>A i j) h,fun h=>Matrix.ext (fun i j=>h i j)⟩
    rw [eq];simp only [setOf_forall]
    exact isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_eq (iv i j) continuous_const))
  have s5:IsClosed {s:Model p|∀x:Vec p,l*OperatorCylinder.qsize x≤GaussianOrthant.bil (Matrix.of s.2.1) x x}:=by
    rw [setOf_forall];exact isClosed_iInter (fun x=>isClosed_le continuous_const (bi x))
  have s6:IsClosed {s:Model p|∀x:Vec p,GaussianOrthant.bil (Matrix.of s.2.1) x x≤u*OperatorCylinder.qsize x}:=by
    rw [setOf_forall];exact isClosed_iInter (fun x=>isClosed_le (bi x) continuous_const)
  apply (isCompact_closedBall (0:Model p) B).of_isClosed_subset
  · exact s0.inter (s1.inter (s2.inter (s3.inter (s4.inter (s5.inter s6)))))
  · intro s h;exact (mem_closedBall_zero_iff).mpr h.1

/-- One uniform bound for all canonical cube critical-value derivatives from zero
through the requested finite order, over the indicated spectral class. -/
theorem uniform_critical_jets (p d:ℕ){l u η B:ℝ}(lp:0<l)(up:0≤u)(ep:0<η):
    ∃C:ℝ,∀s∈certified (p+1) l u η B,∀j≤d,‖iteratedFDeriv ℝ j (canonical (p+1)) s.2‖≤C:=by
  let K:=certified (p+1) l u η B
  have hk:IsCompact K:=compact_certified _ _ _ _ _
  have sm(s:Model (p+1))(hm:s∈K)(j:ℕ):ContDiffAt ℝ (j+1:ℕ) (canonical (p+1)) s.2:=by
    obtain ⟨_,aL,aU,diag,iv,lo,hi⟩:=hm
    exact (canonical_smooth_gaussian p (j+1) (by omega) (Matrix.of s.1) (Matrix.of s.2.1)
      diag iv lp up ep (ep.trans_le aL) aU lo hi).1
  have bound(j:ℕ):∃C:ℝ,∀s∈K, ‖iteratedFDeriv ℝ j (canonical (p+1)) s.2‖≤C:=by
    apply hk.exists_bound_of_continuousOn
    intro s hs
    have c:= (sm s hs j).iteratedFDeriv_right (m:=0) (i:=j) (by simp)
    exact (c.continuousAt.comp continuous_snd.continuousAt).continuousWithinAt
  choose D hD using bound
  refine ⟨∑j∈range (d+1),max (D j) 0,?_⟩
  intro s hs j hj
  exact (hD j s hs).trans ((le_max_left _ _).trans (single_le_sum (f:=fun j=>max (D j) 0)
    (fun j _=>le_max_right _ _) (mem_range.mpr (by omega))))
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_critical_jets
