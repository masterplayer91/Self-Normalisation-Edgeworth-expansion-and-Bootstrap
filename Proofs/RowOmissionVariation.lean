import MixedRowCoefficient
import SmoothRankIncrement
open Filter Set MeasureTheory Metric Function
open scoped Topology ContDiff
noncomputable section
namespace SelfNormalized.CubeTensorMoments
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def fiberJet (j:ℕ)(f:E×ℝ→ℝ)(w:E×ℝ):ℝ:=iteratedDeriv j (fun y=>f (w.1,y)) w.2

theorem fiber_smooth (j k:ℕ){f:E×ℝ→ℝ}(sf:ContDiff ℝ (j+k:ℕ) f):ContDiff ℝ k (fiberJet j f):=by
  induction j generalizing k with
  | zero=>simpa [fiberJet] using sf
  | succ j ih=>
    have s:ContDiff ℝ (k+1:ℕ) (fiberJet j f):=ih (k+1) (by simpa only [Nat.succ_add,Nat.add_succ] using sf)
    have eq:fiberJet (j+1) f=fun w=>(fderiv ℝ (fiberJet j f) w) (0,1):=by
      funext w
      have line:HasDerivAt (fun t:ℝ=>(w.1,t)) (0,1) w.2:=(hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
      have d:=(s.differentiable (by simp) w).hasFDerivAt.comp_hasDerivAt w.2 line
      unfold fiberJet;rw [iteratedDeriv_succ]
      exact d.deriv
    rw [eq];exact (s.fderiv_right (by simp)).clm_apply contDiff_const

def paramRows (i j:ℕ)(F:(E×ℝ)×ℝ→ℝ)(b:E):ℝ:=
  rowCoefficient i j (fun w=>F ((b,w.1),w.2))

theorem param_rows_smooth (i j k:ℕ){F:(E×ℝ)×ℝ→ℝ}(sF:ContDiff ℝ (i+j+k:ℕ) F):ContDiff ℝ k (paramRows i j F):=by
  have s1:ContDiff ℝ (i+k:ℕ) (fiberJet j F):=fiber_smooth j (i+k) (by rwa [show j+(i+k)=i+j+k by omega])
  have s2:=fiber_smooth i k (s1.comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ)))))
  exact (s2.comp (contDiff_id.prodMk (contDiff_const (c:=(0:ℝ))))).div_const _

theorem param_rows_local [FiniteDimensional ℝ E] (i j k:ℕ)(b:E){F:(E×ℝ)×ℝ→ℝ}
    (sF:ContDiffAt ℝ (i+j+k:ℕ) F ((b,0),0)):ContDiffAt ℝ k (paramRows i j F) b:=by
  obtain ⟨G,sg,eq⟩:=global_germ sF
  apply (param_rows_smooth i j k sg).contDiffAt.congr_of_eventuallyEq
  have F0:Tendsto (fun e:E=>((e,(0:ℝ)),(0:ℝ))) (𝓝 b) (𝓝 ((b,0),0)):=
    ((continuous_id.prodMk continuous_const).prodMk continuous_const).continuousAt.tendsto
  filter_upwards [F0.eventually eq.eventually_nhds] with e he
  have tr:Tendsto (fun w:RowPlane=>((e,w.1),w.2)) (𝓝 0) (𝓝 ((e,0),0)):=
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).continuousAt.tendsto
  exact (coefficient_congr (f:=fun w=>G ((e,w.1),w.2)) (g:=fun w=>F ((e,w.1),w.2)) i j (tr.eventually he)).symm

/-- Uniform for small omission z.  The fitted response itself can be a
nonsmooth indicator integral; only the established regularity of its
integral is used.  No derivative of a discrete empirical law is taken. -/
theorem local_omission_variation (i j:ℕ){F:(ℝ×ℝ)×ℝ→ℝ}
    (sF:ContDiffAt ℝ (i+j+1:ℕ) F ((0,0),0)):
    ∃K:ℝ,0≤K ∧ ∀ᶠ z:ℝ in 𝓝 0,|paramRows i j F z-paramRows i j F 0|≤K*|z|:=by
  have s:ContDiffAt ℝ 1 (paramRows i j F) 0:=param_rows_local i j 1 0 sF
  obtain ⟨K,D,nh,l⟩:=s.exists_lipschitzOnWith
  refine ⟨K,K.coe_nonneg,?_⟩
  filter_upwards [nh] with z hz
  simpa [Real.dist_eq] using l.dist_le_mul z hz 0 (mem_of_mem_nhds nh)

end SelfNormalized.CubeTensorMoments
#print axioms SelfNormalized.CubeTensorMoments.local_omission_variation
