import ReferenceRowRemoval
import UniformBaselinePrice
open MeasureTheory Real Set Filter Finset Function Matrix ProbabilityTheory
open scoped BigOperators ContDiff Topology
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification CubeTensorMoments EmpiricalGaussian EmpiricalCube
set_option maxHeartbeats 900000
set_option maxRecDepth 2000

def bareColumn {p}(C:ℝ)(q:FisherState p→ℝ)(w:Nuisance p×ℝ):ℝ:=
  referenceOrdinate 0 w.1.1 w.1.2.1 q w.1.2.2 C 0 0 0 (((w.2,0),0),0)
def baseSlope {p}(C:ℝ)(q:FisherState p→ℝ)(e:Nuisance p):ℝ:=
  fderiv ℝ (bareColumn C q) (e,0) (0,1)
theorem bare_column_smooth {p}(r:ℕ)(r1:1≤r)(C:ℝ)(q:FisherState (p+1)→ℝ)(e:Nuisance (p+1))
    (dg:∀i,e.1 i i=1)(hd:0<Matrix.det e.2.1)(qp:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C)
    (qc:Continuous q)(qr:ContDiffAt ℝ r q (e.1,e.2.2)):
    ContDiffAt ℝ r (bareColumn C q) (e,0):=by
  let v:=fun u:Nuisance (p+1)×ℝ=>((((u.2,u.1,(0:PairRow (p+1))),0),0):ParamPath (p+1))
  have vg:ContDiff ℝ r v:=((contDiff_snd.prodMk (contDiff_fst.prodMk contDiff_const)).prodMk contDiff_const).prodMk contDiff_const
  exact (joint_reference_regular r r1 0 C q (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) e 0 dg hd qp cap qc
    continuous_const (fun _=>continuous_const) (fun _ _=>continuous_const) qr contDiffAt_const (fun _=>contDiffAt_const) (fun _ _=>contDiffAt_const)).comp (e,0) vg.contDiffAt

theorem base_slope_smooth {p}(r:ℕ)(C:ℝ)(q:FisherState (p+1)→ℝ)(e:Nuisance (p+1))
    (dg:∀i,e.1 i i=1)(hd:0<Matrix.det e.2.1)(qp:0<q (e.1,e.2.2))(cap:q (e.1,e.2.2)<C)
    (qc:Continuous q)(qr:ContDiffAt ℝ (r+1:ℕ) q (e.1,e.2.2)):
    ContDiffAt ℝ r (baseSlope C q) e:=by
  have s:=bare_column_smooth (r+1) (by omega) C q e dg hd qp cap qc qr
  have fd:ContDiffAt ℝ r (fderiv ℝ (bareColumn C q)) (e,0):=s.fderiv_right (by simp)
  exact (fd.clm_apply contDiffAt_const).comp e (contDiffAt_id.prodMk contDiffAt_const)

theorem bare_column_level {p}(A H:Mat (p+1))(iv:H*(A*A.transpose)=1)(dg:∀i,(A*A.transpose) i i=1)
    {κ K η a:ℝ}(kp:0<κ)(Kp:0<K)(ep:0<η)(ap:0<a)(au:a≤1-η)(sp:spectrum (A*A.transpose) κ K)
    (C:ℝ)(q:FisherState (p+1)→ℝ)(ge:q=ᶠ[𝓝 ((A*A.transpose:Entries (p+1)),a)] scatterRadius (p+1))
    (cap:q (A*A.transpose,a)<C):
    bareColumn C q ((A*A.transpose,H,a),0)=a:=by
  let R:=A*A.transpose
  have pos(i):0<R i i:=by dsimp [R];rw [dg];norm_num
  have same:A*A.transpose=Matrix.of (corrEntries R):=by ext i j;simp [R,corrEntries,standardized,dg]
  have tr:q (R,a)=factorRadius A a:=ge.eq_of_nhds.trans (scatter_smooth_gaussian p 1 (by decide) A R pos same kp Kp ep ap au sp).2
  have pp:=positive_factor_radius p A dg ep ap au
  have rad:q (R,a)>0:=tr ▸ pp
  let w:PathDomain (p+1):=(((0,0),0),0)
  have ts:totalMark 0 R w=baseAxes R:=anchor_marks ..
  have re:min C (rawRadius q a 0 0 (totalMark 0 R w).2.1 (totalMark 0 R w).2.2.1 (totalMark 0 R w).2.2.2)=q (R,a):=by
    rw [ts];simpa [rawRadius,baseAxes,lin,CubeTensorMoments.bil] using min_eq_right cap.le
  have ht:=zero_ordinate_eq 0 R (H:Entries (p+1)) q a C 0 0 0 (0:PairRow (p+1)) (0:RowPlane) (re ▸ rad)
  change bareColumn C q ((R,H,a),0)=a
  refine ht.trans ?_
  change normalized (p+1) ((pathQ 0 R (H:Entries (p+1)) w,pathMean 0 R w),min C (rawRadius q a 0 0 (totalMark 0 R w).2.1 (totalMark 0 R w).2.2.1 (totalMark 0 R w).2.2.2))=a
  rw [re,tr,show pathQ 0 R (H:Entries (p+1)) w=H from reference_precision_base _ _ _ dg _,show pathMean 0 R w=0 by funext i;simp [pathMean,w]]
  rw [←diagonal_cube_chart A H iv pp,←radius_is_diagonal]
  exact (gaussian_cube_level A dg ep ap au).2.2.2

/-- One common O(z²) error for the zero-row term and all parent levels
and spectra in a compact class. The coefficient is its actual smooth
derivative, independent of n and of fourth or third moments. -/
theorem uniform_bare_column {p}(C:ℝ)(q:FisherState (p+1)→ℝ)
    (U:Set (Nuisance (p+1)))(hc:IsCompact U)(qc:Continuous q)
    (dg:∀e∈U,∀i,e.1 i i=1)(hd:∀e∈U,0<Matrix.det e.2.1)
    (qp:∀e∈U,0<q (e.1,e.2.2))(cap:∀e∈U,q (e.1,e.2.2)<C)
    (qr:∀e∈U,ContDiffAt ℝ 2 q (e.1,e.2.2)):
    ∃L:ℝ,0≤L ∧ ∀ᶠ z:ℝ in 𝓝 0,∀e∈U,
    |bareColumn C q (e,z)-bareColumn C q (e,0)-z*baseSlope C q e|≤L*z^2:=by
  let K:=U ×ˢ ({0}:Set ℝ)
  have hk:IsCompact K:=hc.prod isCompact_singleton
  have reg:∀x∈K,ContDiffAt ℝ 2 (bareColumn C q) x:=by
    rintro ⟨e,z⟩ ⟨he,hz⟩
    change z=0 at hz;subst z
    exact bare_column_smooth 2 (by decide) C q e (dg _ he) (hd _ he) (qp _ he) (cap _ he) qc (qr _ he)
  obtain ⟨d,L,dp,Lp,rem⟩:=EmpiricalPrice.compact_taylor (bareColumn C q) K hk reg
  refine ⟨L,Lp,?_⟩
  filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr dp) dp] with z hz
  intro e he
  have norm:‖((0:Nuisance (p+1)),z)‖=|z|:=by simp [Prod.norm_def,Real.norm_eq_abs]
  have lin:(fderiv ℝ (bareColumn C q) (e,0)) (0,z)=z*baseSlope C q e:=by
    rw [show ((0:Nuisance (p+1)),z)=z • ((0:Nuisance (p+1)),(1:ℝ)) by simp,map_smul];rfl
  have r:‖((0:Nuisance (p+1)),z)‖≤d:=by rw [norm];exact (abs_lt.mpr hz).le
  simpa only [Prod.mk_add_mk,zero_add,add_zero,lin,norm,sq_abs] using (rem (e,0) ⟨he,rfl⟩).2 (0,z) r
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.uniform_bare_column
#print axioms SelfNormalized.CubeDensityChart.bare_column_level
#print axioms SelfNormalized.CubeDensityChart.base_slope_smooth
