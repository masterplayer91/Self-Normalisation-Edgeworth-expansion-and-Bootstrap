import CompactGaussianIntegral
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
open MeasureTheory Real Set Filter
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem triangular {L:E×ℝ→L[ℝ]ℝ} (nz:L (0,1)≠0):
    ∃e:(E×ℝ)≃L[ℝ](E×ℝ),∀x:E×ℝ,e x=(x.1,L x):=by
  let A: E×ℝ →L[ℝ] E×ℝ:=(ContinuousLinearMap.fst ℝ E ℝ).prod L
  have lin (u:E)(s:ℝ):L (u,s)=L (u,0)+s*L (0,1):=by
    calc _=L ((u,0)+s • ((0,1):E×ℝ)):=by congr 1;ext <;> simp
         _=_:=by rw [map_add,map_smul];rfl
  have bi:Function.Bijective (A:E×ℝ→E×ℝ):=by
    constructor
    · rintro ⟨u,s⟩ ⟨v,t⟩ e
      have eq:u=v:=congrArg Prod.fst e
      have eq':L (u,s)=L (v,t):=congrArg Prod.snd e
      subst v
      refine Prod.ext ?_ ?_
      · rfl
      change s=t
      rw [lin u s,lin u t] at eq'
      exact mul_right_cancel₀ nz (add_left_cancel eq')
    · rintro ⟨u,b⟩
      refine ⟨(u,(b-L (u,0))/L (0,1)),?_⟩
      refine Prod.ext ?_ ?_
      · rfl
      change L (u,_)=b
      rw [lin,div_mul_cancel₀ _ nz];ring
  let e: (E×ℝ)≃L[ℝ](E×ℝ):=(LinearEquiv.ofBijective A.toLinearMap bi).toContinuousLinearEquiv
  exact ⟨e,fun _=>rfl⟩

/-- Parameterized scalar inverse of a true CDF. It is the unique local
solution in the regular neighborhood and carries every finite derivative
of the original CDF. -/
theorem critical_radius_ift (F:E×ℝ→ℝ)(x:E×ℝ)(r:ℕ)(rp:1≤r)
    (sf:ContDiffAt ℝ r F x)(nz:(fderiv ℝ F x) (0,1)≠0):
    ∃q:E×ℝ→ℝ, ContDiffAt ℝ r q (x.1,F x) ∧ q (x.1,F x)=x.2 ∧
      (∀ᶠ y in 𝓝 (x.1,F x), F (y.1,q y)=y.2) ∧
      ∀ᶠ z in 𝓝 x,q (z.1,F z)=z.2:=by
  have pos:1≤(r:WithTop ℕ∞):=by exact_mod_cast rp
  let f:=fun z:E×ℝ=>(z.1,F z)
  obtain ⟨e,form⟩:=triangular nz
  have eqn:((ContinuousLinearMap.fst ℝ E ℝ).prod (fderiv ℝ F x))=(e:E×ℝ→L[ℝ]E×ℝ):=
    ContinuousLinearMap.ext (fun z=>(form z).symm)
  have gf:ContDiffAt ℝ r f x:=contDiffAt_fst.prodMk sf
  have df:HasFDerivAt f (e:E×ℝ→L[ℝ]E×ℝ) x:=by
    rw [←eqn];exact (hasFDerivAt_fst).prodMk (sf.differentiableAt pos).hasFDerivAt
  let V:=gf.localInverse df pos
  have invV:ContDiffAt ℝ r V (f x):=gf.to_localInverse df pos
  have atx:V (f x)=x:=gf.localInverse_apply_image df pos
  have rd:∀ᶠ y in 𝓝 (f x),f (V y)=y:=(gf.hasStrictFDerivAt' df pos).eventually_right_inverse
  have ld:∀ᶠ z in 𝓝 x,V (f z)=z:=(gf.hasStrictFDerivAt' df pos).eventually_left_inverse
  refine ⟨(fun y=>(V y).2),contDiffAt_snd.comp _ invV,congrArg Prod.snd atx,?_,?_⟩
  · filter_upwards [rd] with y hy
    have first:(V y).1=y.1:=by change (f (V y)).1=y.1;rw [hy]
    have second:F (V y)=y.2:=congrArg Prod.snd hy
    rw [←first];exact second
  · filter_upwards [ld] with z hz
    exact congrArg Prod.snd hz

end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.critical_radius_ift
