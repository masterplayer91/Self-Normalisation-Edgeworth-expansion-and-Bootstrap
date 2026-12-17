import GaussianMarkChart
open MeasureTheory Set Real Filter Metric Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil covariance_precision_bounds)

def covCdf {p:ℕ}(s:Entries p×ℝ):ℝ:=ortCdf (CubeDensityChart.invEntries s.1,s.2)

theorem covariance_smooth_law {p:ℕ}(A:M p)(z:ℝ)(r:ℕ){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K):
  ContDiffAt ℝ r covCdf (gram A,z) ∧ covCdf (gram A,z)=diagonalCdf A false z:=by
  let R:=gram A;let J:=R⁻¹
  obtain ⟨iv,_,lo,_⟩:=covariance_precision_bounds R (sym_gram A) kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  have det:R.det≠0:=by have q:=congrArg Matrix.det iv;simp only [Matrix.det_mul,Matrix.det_one] at q;intro e;rw [e,mul_zero] at q;exact zero_ne_one q
  let s:Entries p×ℝ:=(gram A,z)
  have ch:ContDiffAt ℝ r (fun w:Entries p×ℝ=>(CubeDensityChart.invEntries w.1,w.2)) s:=((CubeDensityChart.inv_smooth r det).comp s contDiffAt_fst).prodMk contDiffAt_snd
  exact ⟨ContDiffAt.comp (g:=ortCdf) (f:=fun w:Entries p×ℝ=>(CubeDensityChart.invEntries w.1,w.2)) s (ortCdf_smooth J z (inv_pos.mpr Kp) lo r) ch,chart_at_law A J iv z⟩

theorem cov_gradient {p:ℕ}(A:M (p+1))(H:Entries (p+1))(sy:∀i j,H i j=H j i)(z:ℝ){κ K:ℝ}
    (kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K):
   (fderiv ℝ covCdf (gram A,z)) (H,0)=covBoundary A (Matrix.of H) z:=by
  let R:Entries (p+1):=gram A;let S:=fun t:ℝ=>Matrix.of (R+t • H);let D:=fun t=>factorOf (S t)
  have s0:S 0=gram A:=by simp [S,R];rfl
  have dS(i j):HasDerivAt (fun t=>S t i j) (H i j) 0:=by
    change HasDerivAt (fun t=>R i j+t*H i j) _ 0;simpa using ((hasDerivAt_id (0:ℝ)).mul_const (H i j)).const_add (R i j)
  have reg:=local_spectrum S kp (s0 ▸ sp) (fun i j=>(dS i j).continuousAt)
  have sym(t:ℝ):(S t).transpose=S t:=by ext i j;change gram A j i+t*H j i=gram A i j+t*H i j;rw [sym_gram A j i,sy j i]
  have eg:∀ᶠt in 𝓝 (0:ℝ),gram (D t)=S t:=by filter_upwards [reg] with t st;exact gram_factorOf (S t) (ps_of_spectrum _ (sym t) (half_pos kp).le st)
  have at0:=mem_of_mem_nhds eg
  change gram (D 0)=S 0 at at0
  have q0:=at0.trans s0
  have ds(i j):HasDerivAt (fun t=>gram (D t) i j) (H i j) 0:=(dS i j).congr_of_eventuallyEq (by filter_upwards [eg] with t e;rw [e])
  have P:=threshold_curve D (Matrix.of H) (Matrix.ext (fun i j=>sy j i)) kp Kp (q0 ▸ sp) ds z 0
  simp only [zero_mul,mul_zero,add_zero,zero_add] at P
  have e:∀ᶠt in 𝓝 (0:ℝ),covCdf (R+t • H,z)=diagonalCdf (D t) false z:=by
    filter_upwards [reg,eg] with t st eq
    have m:= (covariance_smooth_law (D t) z 1 (half_pos kp) (add_pos Kp (half_pos kp)) (eq ▸ st)).2
    rw [eq] at m;exact m
  have Q:= P.congr_of_eventuallyEq e
  have smooth:ContDiffAt ℝ 1 covCdf (R,z):=(covariance_smooth_law A z 1 kp Kp sp).1
  have ds:HasDerivAt (fun t:ℝ=>(R+t • H,z)) (H,0) 0:=
    (show HasDerivAt (fun t:ℝ=>R+t • H) H 0 by simpa using ((hasDerivAt_id (0:ℝ)).smul_const H).const_add R).prodMk (hasDerivAt_const _ _)
  have df:HasFDerivAt covCdf (fderiv ℝ covCdf (R,z)) (R+(0:ℝ) • H,z):=by simpa using (smooth.differentiableAt le_rfl).hasFDerivAt
  have eq:factorBox (D 0) (fun _=>Iic z)=factorBox A (fun _=>Iic z):=by
    obtain ⟨_,_,b⟩:=uniform_cov_box (p+1) kp Kp;funext x
    have v:=b (D 0) A (q0 ▸ sp) sp 0 le_rfl (fun i j=>by rw [q0];simp) (fun _=>Iic z) (fun _=>measurableSet_Iic) x
    simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using v
  have h:= (HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(R+t • H,z)) 0 df ds).unique Q
  simpa only [covBoundary,eq] using h

def massClass (p:ℕ)(κ K B:ℝ):Set (Entries p×ℝ):={s|‖s‖≤B ∧ (∀i j,s.1 i j=s.1 j i) ∧ spectrum (Matrix.of s.1) κ K}
theorem massClass_compact (p:ℕ)(κ K B:ℝ):IsCompact (massClass p κ K B):=by
  have e(i j:Fin p):Continuous (fun q:Entries p×ℝ=>q.1 i j):=(continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have f(x:Vec p):Continuous (fun w:Entries p×ℝ=>bil (Matrix.of w.1) x x):=by simp only [bil,Matrix.of_apply];fun_prop
  have cl:IsClosed {s:Entries p×ℝ|EmpiricalGaussian.spectrum (Matrix.of s.1) κ K}:=by
    unfold EmpiricalGaussian.spectrum;simp only [setOf_forall];apply isClosed_iInter;intro x;exact (isClosed_le continuous_const (f x)).inter (isClosed_le (f x) continuous_const)
  have cs:IsClosed {s:Entries p×ℝ|∀i j,s.1 i j=s.1 j i}:=by simp only [setOf_forall];exact isClosed_iInter (fun i=>isClosed_iInter (fun j=>isClosed_eq (e i j) (e j i)))
  exact (isCompact_closedBall (0:Entries p×ℝ) B).of_isClosed_subset ((isClosed_le continuous_norm continuous_const).inter (cs.inter cl)) (fun s hs=>mem_closedBall_zero_iff.mpr hs.1)

theorem uniform_price_remainder (p:ℕ){κ K B:ℝ}(kp:0<κ)(Kp:0<K):
  ∃δ C:ℝ,0<δ ∧ 0≤C ∧ ∀(A D:M (p+1))(z:ℝ),
    let R:Entries (p+1):=gram A;let Q:Entries (p+1):=gram D;let E:=Q-R
    ‖(R,z)‖≤B → spectrum (gram A) κ K → spectrum (gram D) κ K → ‖E‖≤δ →
    |diagonalCdf D false z-diagonalCdf A false z-covBoundary A (Matrix.of E) z|≤C*‖E‖^2:=by
  have sm(s:Entries (p+1)×ℝ)(hs:s∈massClass (p+1) κ K B):ContDiffAt ℝ 2 covCdf s:=by
    obtain ⟨_,sy,sp⟩:=hs;let R:=Matrix.of s.1
    have g:=gram_factorOf R (ps_of_spectrum R (Matrix.ext (fun i j=>sy j i)) kp.le sp)
    have se:spectrum (gram (factorOf R)) κ K:=by rw [g];exact sp
    have m:=(covariance_smooth_law (factorOf R) s.2 2 kp Kp se).1
    rw [g] at m;exact m
  obtain ⟨d,C,dp,c0,h⟩:=compact_taylor _ _ (massClass_compact (p+1) κ K B) sm
  refine ⟨d,C,dp,c0,?_⟩
  intro A D z R Q E nb sa sd small
  have rb:(R,z)∈massClass (p+1) κ K B:=⟨nb,sym_gram A,sa⟩
  have normE:‖(E,(0:ℝ))‖=‖E‖:=by simp [Prod.norm_def]
  have sy(i j):E i j=E j i:=by change gram D i j-gram A i j=gram D j i-gram A j i;rw [sym_gram D i j,sym_gram A i j]
  have rem:=(h (R,z) rb).2 (E,(0:ℝ)) (normE ▸ small)
  have pth:(R,z)+(E,0)=(Q,z):=by ext <;> simp [E,R,Q]
  rw [pth,normE,(covariance_smooth_law D z 2 kp Kp sd).2,(covariance_smooth_law A z 2 kp Kp sa).2,cov_gradient A E sy z kp Kp sa] at rem
  exact rem
end SelfNormalized.EmpiricalPrice
#print axioms SelfNormalized.EmpiricalPrice.uniform_price_remainder
