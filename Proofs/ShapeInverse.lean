import FittedFace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecificLimits.Normed
open MeasureTheory Real Set
open scoped NNReal ContDiff
noncomputable section
namespace SelfNormalized.ShapeInverse
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Global implicit coordinate change for a moving orthant. A smooth
contraction perturbation of the identity gives a globally smooth inverse,
with its inverse derivative norm at most two. The dimension can be zero. -/
theorem inverse_of_half {r:ℕ}(hr:1≤r)(g:E→E)(hg:ContDiff ℝ r g)
    (lip:LipschitzWith (1/2:ℝ≥0) g):
    ∃f:E≃ₜE,(∀x,f x=x-g x) ∧ ContDiff ℝ r (f.symm:E→E) ∧
      LipschitzWith 2 (f.symm:E→E) ∧ ∀y,‖fderiv ℝ (f.symm:E→E) y‖≤2:=by
  let F:=fun x:E=>x-g x
  let idL:=ContinuousLinearEquiv.refl ℝ E
  let half:ℝ≥0:=1/2
  have ap:ApproximatesLinearOn F (idL:E→L[ℝ]E) univ half:=by
    intro x _ y _
    change ‖(x-g x)-(y-g y)-(x-y)‖≤(half:ℝ)*‖x-y‖
    rw [show (x-g x)-(y-g y)-(x-y)=g y-g x by abel,norm_sub_rev]
    exact lipschitzWith_iff_norm_sub_le.mp lip x y
  have eps:Subsingleton E ∨ half<‖(idL.symm:E→L[ℝ]E)‖₊⁻¹:=by
    cases subsingleton_or_nontrivial E with
    | inl h=>exact Or.inl h
    | inr h=>
      letI:=h
      right;norm_num [idL,half,ContinuousLinearEquiv.coe_refl,ContinuousLinearMap.nnnorm_id]
      exact_mod_cast (by norm_num:(2:ℝ)⁻¹<1)
  let f:=ap.toHomeomorph F eps
  have eqn(x:E): f x=F x:=rfl
  have lf:LipschitzWith 2 (f.symm:E→E):=by
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    have L:=lipschitzWith_iff_norm_sub_le.mp lip (f.symm x) (f.symm y)
    have eqw (x:E):f.symm x=x+g (f.symm x):=by
      have e:=eqn (f.symm x);rw [f.apply_symm_apply] at e;dsimp only [F] at e
      exact sub_eq_iff_eq_add.mp e.symm
    have rep:f.symm x-f.symm y=(x-y)+(g (f.symm x)-g (f.symm y)):=by
      conv_lhs=>rw [eqw x,eqw y]
      abel
    have ab:=norm_add_le (x-y) (g (f.symm x)-g (f.symm y))
    rw [←rep] at ab;norm_num at L ⊢;linarith
  have df: Differentiable ℝ g:=hg.differentiable (by exact_mod_cast hr)
  have inv(x:E):IsUnit (1-fderiv ℝ g x):=isUnit_one_sub_of_norm_lt_one
     ((norm_fderiv_le_of_lipschitz ℝ lip).trans_lt (by norm_num))
  let e:=fun x:E=>ContinuousLinearEquiv.ofUnit (inv x).unit
  have der(x:E):HasFDerivAt f (e x:E→L[ℝ]E) x:=by
    have val:(e x:E→L[ℝ]E)=1-fderiv ℝ g x:=(inv x).unit_spec
    rw [val]
    exact (hasFDerivAt_id x).sub (df x).hasFDerivAt
  have reg:=f.contDiff_symm der (contDiff_id.sub hg)
  exact ⟨f,eqn,reg,lf,fun y=>by simpa using (norm_fderiv_le_of_lipschitz (x₀:=y) ℝ lf)⟩
end SelfNormalized.ShapeInverse
