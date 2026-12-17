import PositiveCubeSlope
import SmoothCriticalRadius
import EmpiricalGaussianPrepivot
open MeasureTheory ProbabilityTheory Real Set Matrix Filter Finset
open scoped ContDiff Topology BigOperators
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Experiments Specification EmpiricalCube EmpiricalGaussian EmpiricalPrepivot

theorem radius_is_diagonal {p:ℕ}[NeZero p](A:Mat p)(t:ℝ):
    radiusCDF A t=diagonalCdf A true t:=by
  unfold diagonalCdf ProjectedSandwich.factorLaw
  rw [map_measureReal_apply (by unfold Matrix.mulVec dotProduct;fun_prop) (test_meas ..)]
  unfold radiusCDF
  congr 1;ext z;change ‖A*ᵥz‖≤t ↔ ∀j,|((A*ᵥz) j)|≤t
  exact pi_norm_le_iff_of_nonempty _

theorem radius_strict {p:ℕ}[NeZero p](A:Mat p)(diag:∀i,(A*A.transpose) i i=1):
    StrictMonoOn (radiusCDF A) (Ici 0):=by
  let j:Fin p:=Classical.arbitrary _
  have cm:Continuous A.mulVec:=by unfold Matrix.mulVec dotProduct;fun_prop
  have nz:∃x:Vec p,0<‖A*ᵥ x‖:=by
    refine ⟨(fun i=>A j i),norm_pos_iff.mpr ?_⟩;intro zero
    have h:=congrFun zero j
    change (∑i,A j i*A j i)=0 at h
    have g:=diag j
    change (∑i,A j i*A j i)=1 at g
    linarith
  apply gaussian_radius_strict (fun z=>‖A*ᵥz‖) cm.norm _ nz
  intro q qp z
  simp [Matrix.mulVec_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg qp]

theorem positive_factor_radius (p:ℕ)(A:Mat (p+1))(diag:∀i,(A*A.transpose) i i=1)
    {a η:ℝ}(ep:0<η)(ap:0<a)(au:a≤1-η):
    0<factorRadius A a:=by
  obtain ⟨_,nonneg,_,rank⟩:=gaussian_cube_level A diag ep ap au
  by_contra! ng
  have v:=le_antisymm ng nonneg
  rw [v,radius_is_diagonal] at rank
  have s:testSet (p:=p+1) true 0⊆(fun x:Vec (p+1)=>x 0)⁻¹' ({0}:Set ℝ):=by
    intro x hx
    have l:|x 0|≤0:=hx 0
    exact abs_eq_zero.mp (le_antisymm l (abs_nonneg _))
  have upper:diagonalCdf A true 0≤(gaussianReal 0 1).real ({0}:Set ℝ):=by
    apply (measureReal_mono (μ:=ProjectedSandwich.factorLaw A) s).trans_eq
    rw [←map_measureReal_apply (measurable_pi_apply _) (measurableSet_singleton _),ProjectedSandwich.factorLaw_marginal A diag]
  have zz:(gaussianReal 0 1) ({0}:Set ℝ)=0:=(gaussianReal_absolutelyContinuous 0 (by norm_num)) (measure_singleton (0:ℝ))
  rw [measureReal_def,zz,ENNReal.toReal_zero] at upper;linarith

/-- The actual centered Gaussian inverse, as the restriction of a smooth
function of precision and level. One neighborhood works for all possible
choices of covariance square root. -/
theorem actual_critical_chart (p r:ℕ)(rp:1≤r)(A H:Mat (p+1)) (diag:∀i,(A*A.transpose) i i=1)
    (iv:H*(A*A.transpose)=1) {l u a η:ℝ} (lp:0<l)(up:0≤u)(ep:0<η)(ap:0<a)(au:a≤1-η)
    (lo:∀x,l*OperatorCylinder.qsize x≤GaussianOrthant.bil H x x)
    (hi:∀x,GaussianOrthant.bil H x x≤u*OperatorCylinder.qsize x):
    ∃q:Entries (p+1)×ℝ→ℝ,ContDiffAt ℝ r q (H,a) ∧ q (H,a)=factorRadius A a ∧
      ∀ᶠ w:Entries (p+1)×ℝ in 𝓝 (H,a),∀D:Mat (p+1),
        (∀j,(D*D.transpose) j j=1) → (Matrix.of w.1)*(D*D.transpose)=1 → q w=factorRadius D w.2:=by
  let t:=factorRadius A a
  have tp:0<t:=positive_factor_radius p A diag ep ap au
  have rank:radiusCDF A t=a:=(gaussian_cube_level A diag ep ap au).2.2.2
  let H':Entries (p+1):=H
  let b:=(H',(0:Vec (p+1)))
  let F:=normalized (p+1)
  have base:F (b,t)=a:=by change normalized (p+1) ((H,0),t)=a;rw [←diagonal_cube_chart A H iv tp,←radius_is_diagonal];exact rank
  have hdet:0<H.det:=by
    have dt:=congrArg Matrix.det iv
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at dt
    apply lt_of_not_ge;intro hb
    have z:=mul_nonpos_of_nonpos_of_nonneg hb (mul_self_nonneg A.det);rw [dt] at z;norm_num at z
  obtain ⟨q,sq,eqv,sv,_⟩:=CubeTensorMoments.critical_radius_ift F (b,t) r rp (normalized_smooth r _ hdet)
    (positive_radius_gradient p A H iv lp up tp lo hi).ne'
  have atbase:q (b,a)=t:=by simpa only [base] using eqv
  rw [base] at sq sv
  let f:=fun w:Entries (p+1)×ℝ=>((w.1,(0:Vec (p+1))),w.2)
  have smooth:ContDiff ℝ r f:=(contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have f0:f (H',a)=(b,a):=rfl
  refine ⟨fun w=>q (f w), sq.comp (H',a) smooth.contDiffAt,atbase,?_⟩
  have tf:Tendsto f (𝓝 (H',a)) (𝓝 (b,a)):=smooth.continuous.continuousAt.tendsto
  have stable:=tf.eventually sv
  have qp:∀ᶠ w:Entries (p+1)×ℝ in 𝓝 (H',a),0<q (f w):=by
    exact ((sq.continuousAt.tendsto.comp tf).eventually (Ioi_mem_nhds (atbase.symm ▸ tp)))
  have aup:a<1-η/2:=by linarith
  have low:∀ᶠ w:Entries (p+1)×ℝ in 𝓝 (H',a),0<w.2:=continuous_snd.continuousAt.eventually (Ioi_mem_nhds ap)
  have high:∀ᶠ w:Entries (p+1)×ℝ in 𝓝 (H',a),w.2<1-η/2:=continuous_snd.continuousAt.eventually (Iio_mem_nhds aup)
  filter_upwards [stable,qp,low,high] with w ww pos wp wh
  intro D ddiv inv
  have qlv:radiusCDF D (q (f w))=w.2:=by
    rw [radius_is_diagonal,diagonal_cube_chart _ _ inv pos];exact ww
  obtain ⟨_,radn,_,eqr⟩:=gaussian_cube_level D ddiv (by linarith:0<η/2) wp wh.le
  apply (radius_strict D ddiv).injOn pos.le radn
  exact qlv.trans eqr.symm

end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.actual_critical_chart
