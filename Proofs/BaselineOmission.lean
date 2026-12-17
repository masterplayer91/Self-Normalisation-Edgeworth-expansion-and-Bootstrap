import SmoothRankIncrement
open Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments

/-- In the zero-row reference experiment the honest cubic and quartic
fit contributes at order z². A potentially y-dependent additive level
component has smooth amplitude z². This lemma retains the genuine
coefficient of the remaining order-z shift and quantifies both errors. -/
theorem diagonal_reference (F:(ℝ×ℝ)×ℝ→ℝ)(sF:ContDiffAt ℝ 2 F ((0,0),0))
    (k:ℝ)(rank:∀ᶠ u:ℝ in 𝓝 0,F ((0,u),0)=F ((0,0),0)+u*k):
    ∃C:ℝ,0≤C ∧ ∀ᶠ z:ℝ in 𝓝 0,|F ((z,z),z^2)-F ((z,0),0)-z*k|≤C*z^2:=by
  let G:=fun w:ℝ×ℝ=>F (w,0)
  have sg:ContDiffAt ℝ (1+1:ℕ) G (0,0):=sF.comp (0,0) (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨V,sv,V0,eq⟩:=local_rank_increment (r:=1) G sg
  have v0:V (0,0)=k:=by
    have line:HasDerivAt (fun u:ℝ=>((0:ℝ),u)) (0,1) 0:=(hasDerivAt_const 0 (0:ℝ)).prodMk (hasDerivAt_id _)
    have d:HasDerivAt (fun u:ℝ=>G (0,u)) ((fderiv ℝ G (0,0)) (0,1)) 0:=(sg.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 line
    have d':HasDerivAt (fun u:ℝ=>F ((0,0),0)+u*k) k 0:=by simpa using (hasDerivAt_const 0 (F ((0,0),0))).add ((hasDerivAt_id (0:ℝ)).mul_const k)
    exact V0.trans (d.unique (d'.congr_of_eventuallyEq rank))
  obtain ⟨L,D,nD,l⟩:=(sF.of_le (by norm_num: (1:WithTop ℕ∞)≤2)).exists_lipschitzOnWith
  obtain ⟨K,U,nU,lin⟩:=sv.contDiffAt.exists_lipschitzOnWith (x:=(0,0))
  have a:Tendsto (fun z:ℝ=>((z,z),z^2)) (𝓝 0) (𝓝 ((0,0),0)):=by simpa using (((continuous_id.prodMk continuous_id).prodMk (continuous_id.pow 2)).continuousAt (x:=(0:ℝ))).tendsto
  have b:Tendsto (fun z:ℝ=>((z,z),(0:ℝ))) (𝓝 0) (𝓝 ((0,0),0)):=((continuous_id.prodMk continuous_id).prodMk continuous_const).continuousAt.tendsto
  have c:Tendsto (fun z:ℝ=>(z,z)) (𝓝 0) (𝓝 (0,0)):=(continuous_id.prodMk continuous_id).continuousAt.tendsto
  refine ⟨L+K,by positivity,?_⟩
  filter_upwards [a.eventually nD,b.eventually nD,c.eventually nU,c.eventually eq] with z d1 d0 u e
  have dl:=l.dist_le_mul _ d1 _ d0
  have dk:=lin.dist_le_mul _ u _ (mem_of_mem_nhds nU)
  have e1:|F ((z,z),z^2)-G (z,z)|≤L*(z^2):=by simpa [G,Prod.dist_eq,Real.dist_eq,abs_of_nonneg (sq_nonneg z),max_eq_right (sq_nonneg z)] using dl
  rw [v0] at dk
  have e2:|V (z,z)-k|≤K*|z|:=by simpa [Prod.dist_eq,Real.dist_eq,v0] using dk
  have e3:|G (z,z)-G (z,0)-z*k|=|z| *|V (z,z)-k|:=by change G (z,z)-G (z,0)=z*V (z,z) at e;rw [e,←mul_sub,abs_mul]
  have eq0:F ((z,z),z^2)-F ((z,0),0)-z*k=(F ((z,z),z^2)-G (z,z))+(G (z,z)-G (z,0)-z*k):=by dsimp only [G];ring
  rw [eq0];apply (abs_add_le ..).trans
  rw [e3]
  calc _≤L*z^2+|z| *(K*|z|):=add_le_add e1 (mul_le_mul_of_nonneg_left e2 (abs_nonneg _))
       _=(L+K)*z^2:=by rw [show |z| *(K*|z|)=K*|z|^2 by ring,sq_abs];ring
end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.diagonal_reference
