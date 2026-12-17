import ActualCubeCritical
open MeasureTheory Real Metric Set Filter Finset
open scoped ContDiff Topology BigOperators Pointwise
noncomputable section
namespace SelfNormalized.CubeDensityChart
open Specification Experiments EmpiricalGaussian EmpiricalCube

def canonical (p:ℕ)(w:Entries p×ℝ):ℝ:=sInf {t:ℝ|0<t ∧ w.2≤normalized p ((w.1,0),t)}

theorem positive_mass (p:ℕ):0<standardMass p:=by
  have h:=mass_pos (p:=p) (by norm_num:0<(1:ℝ))
  convert h using 1
  unfold standardMass mass rad OperatorCylinder.qsize
  congr 1;funext x;congr 1;ring

theorem scale_chart (p:ℕ)(H:Entries p){t:ℝ}(tp:0<t):
    normalized p ((H,0),t)=(sqrt (Matrix.det H)/standardMass p)*∫y in closedBall (0:Vec p) t,shape H y:=by
  have sp:t • closedBall (0:Vec p) (1:ℝ)=closedBall 0 t:=by
    rw [_root_.smul_closedBall' tp.ne' (0:Vec p) 1];simp [Real.norm_eq_abs,abs_of_pos tp]
  have sc:=(volume:Measure (Vec p)).setIntegral_comp_smul_of_pos (shape (Matrix.of H)) (closedBall (0:Vec p) 1) tp
  simp only [sp,Module.finrank_pi_fintype,Module.finrank_self,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.mul_one,smul_eq_mul] at sc
  unfold normalized
  simp only [sub_zero]
  change (t^p*√(Matrix.det H)/standardMass p)*(∫y in closedBall (0:Vec p) 1,shape (Matrix.of H) (t • y))=_
  rw [sc]
  let I:=∫y in closedBall (0:Vec p) t,shape (Matrix.of H) y
  change (t^p*√(Matrix.det H)/standardMass p)*((t^p)⁻¹*I)=√(Matrix.det H)/standardMass p*I
  calc _=(t^p*(t^p)⁻¹)*(√(Matrix.det H)/standardMass p*I):=by ring
       _=_:=by rw [mul_inv_cancel₀ (pow_ne_zero p tp.ne'),one_mul]

theorem strict_chart {p:ℕ}[NeZero p](H:Entries p)(dt:0<Matrix.det H):
    StrictMonoOn (fun t=>normalized p ((H,0),t)) (Ioi (0:ℝ)):=by
  rintro s sp t tp st
  change normalized p ((H,0),s)<normalized p ((H,0),t)
  rw [scale_chart p H sp,scale_chart p H tp]
  apply mul_lt_mul_of_pos_left _ (div_pos (sqrt_pos.mpr dt) (positive_mass p))
  have cc:Continuous (shape (Matrix.of H)):=by unfold shape GaussianOrthant.bil;fun_prop
  let S:=closedBall (0:Vec p) s;let T:=closedBall (0:Vec p) t
  have sub:S⊆T:=closedBall_subset_closedBall st.le
  have it:IntegrableOn (shape (Matrix.of H)) T:=cc.continuousOn.integrableOn_compact (isCompact_closedBall ..)
  have ip:IntegrableOn (shape (Matrix.of H)) (T\S):=it.mono_set Set.diff_subset
  have m:0<(volume:Measure (Vec p)) (T\S):=by
    let O:={z:Vec p|‖z‖∈Ioo s t}
    have op:IsOpen O:=isOpen_Ioo.preimage continuous_norm
    have non:O.Nonempty:=by
      let v:Vec p:=fun _=>(s+t)/2
      refine ⟨v,?_⟩
      have vs:‖v‖=(s+t)/2:=by change ‖fun _:Fin p=>(s+t)/2‖=_;rw [pi_norm_const];exact abs_of_nonneg (by have hs:0<s:=sp;have ht:0<t:=tp;linarith)
      change ‖v‖∈Ioo s t
      rw [vs];exact ⟨by linarith,by linarith⟩
    apply (op.measure_pos volume non).trans_le (measure_mono _)
    intro z hz;have a:=hz.1;have b:=hz.2
    exact ⟨by simpa only [T,Metric.mem_closedBall,dist_zero_right] using b.le,
      by simpa only [S,Metric.mem_closedBall,dist_zero_right,not_le] using a⟩
  have hpos(z:Vec p):0<shape (Matrix.of H) z:=exp_pos _
  have supp:Function.support (shape (Matrix.of H))=univ:=by ext z;simp [Function.mem_support,(hpos z).ne']
  have ib:0<∫y in T\S,shape (Matrix.of H) y:=(setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun z=>(hpos z).le)) ip).2 (by simpa [supp] using m)
  rw [integral_diff (Metric.isClosed_closedBall.measurableSet) it sub] at ib
  exact sub_pos.mp ib

theorem canonical_of_value {p:ℕ}[NeZero p](H:Entries p){a t:ℝ}(dt:0<Matrix.det H)(tp:0<t)
    (ht:normalized p ((H,0),t)=a):
    canonical p (H,a)=t:=by
  let R: Set ℝ:={s | 0<s ∧ a≤normalized p ((H,0),s)}
  have mt:t∈R:=⟨tp,ht.ge⟩
  change sInf R=t
  apply le_antisymm (csInf_le ⟨0,fun _ h=>h.1.le⟩ mt)
  apply le_csInf ⟨t,mt⟩
  intro s hs
  apply le_of_not_gt;intro lt
  have q:=strict_chart H dt hs.1 tp lt
  exact (not_lt_of_ge (hs.2.trans' ht.le)) q

theorem canonical_smooth_gaussian (p r:ℕ)(rp:1≤r)(A H:Mat (p+1))(diag:∀i,(A*A.transpose) i i=1)
    (iv:H*(A*A.transpose)=1) {l u a η:ℝ} (lp:0<l)(up:0≤u)(ep:0<η)(ap:0<a)(au:a≤1-η)
    (lo:∀x,l*OperatorCylinder.qsize x≤GaussianOrthant.bil H x x)
    (hi:∀x,GaussianOrthant.bil H x x≤u*OperatorCylinder.qsize x):
    ContDiffAt ℝ r (canonical (p+1)) (H,a) ∧ canonical (p+1) (H,a)=factorRadius A a:=by
  let t:=factorRadius A a; let H':Entries (p+1):=H;let b:=(H',(0:Vec (p+1)))
  let F:=normalized (p+1)
  have tp:0<t:=positive_factor_radius p A diag ep ap au
  have base:F (b,t)=a:=by
    change normalized (p+1) ((H,0),t)=a
    rw [←diagonal_cube_chart A H iv tp,←radius_is_diagonal];exact (gaussian_cube_level A diag ep ap au).2.2.2
  have dt:0<H.det:=by
    have g:=congrArg Matrix.det iv
    simp only [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at g
    apply lt_of_not_ge;intro hb;have z:=mul_nonpos_of_nonpos_of_nonneg hb (mul_self_nonneg A.det);rw [g] at z;norm_num at z
  obtain ⟨q,sq,eqv,sv,_⟩:=CubeTensorMoments.critical_radius_ift F (b,t) r rp (normalized_smooth r _ dt)
    (positive_radius_gradient p A H iv lp up tp lo hi).ne'
  rw [base] at sq eqv sv
  let f:=fun w:Entries (p+1)×ℝ=>((w.1,(0:Vec (p+1))),w.2)
  have sm:ContDiff ℝ r f:=(contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd
  have tf:Tendsto f (𝓝 (H',a)) (𝓝 (b,a)):=sm.continuous.continuousAt.tendsto
  have stable:=tf.eventually sv
  have qp:∀ᶠ w:Entries (p+1)×ℝ in 𝓝 (H',a),0<q (f w):=(sq.continuousAt.tendsto.comp tf).eventually (Ioi_mem_nhds (eqv.symm ▸ tp))
  have Dc:Continuous (fun w:Entries (p+1)×ℝ=>Matrix.det w.1):=by simp only [Matrix.det_apply'];fun_prop
  have dp:=Dc.continuousAt (x:=(H',a)) |>.eventually (Ioi_mem_nhds dt)
  refine ⟨(sq.comp (H',a) sm.contDiffAt).congr_of_eventuallyEq ?_,canonical_of_value H' dt tp base⟩
  filter_upwards [dp,qp,stable] with w wdt wqp ws
  exact canonical_of_value w.1 wdt wqp ws
end SelfNormalized.CubeDensityChart
#print axioms SelfNormalized.CubeDensityChart.canonical_smooth_gaussian
