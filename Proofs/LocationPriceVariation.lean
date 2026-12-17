import LocationCovarianceChart
open MeasureTheory Set Real Filter Finset
open scoped Topology ContDiff BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalPrice
open Specification GrowingGaussian EmpiricalGaussian OperatorCylinder
def locDrift {p}(A:M p)(z:ℝ)(v:Vec p):ℝ:=-∑i,v i*ddWord (factorBox A (fun _=>Iic z)) [i] 0

theorem price_vector_gradient {p:ℕ}(A:M (p+1))(H:Entries (p+1))(sy:∀i j,H i j=H j i)
    (z:ℝ)(v:Vec (p+1)){κ K:ℝ}(kp:0<κ)(Kp:0<K)(sp:spectrum (gram A) κ K):
    (fderiv ℝ (varMark []) (diagonalEmbed (gram A,z))) (H,v)=locDrift A z v+covBoundary A (Matrix.of H) z:=by
  let R:Entries (p+1):=gram A;let S:=fun t:ℝ=>Matrix.of (R+t • H);let D:=fun t=>factorOf (S t)
  let y:Vec (p+1):=fun _=>z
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
  have P:=price_covariance_curve D (Matrix.of H) (Matrix.ext (fun i j=>sy j i)) kp Kp (q0 ▸ sp) ds (fun _=>Iic z)
     (fun _=>measurableSet_Iic) (0:Vec (p+1)) (-v)
  have e:∀ᶠt in 𝓝 (0:ℝ),varMark [] (R+t • H,y+t • v)=factorBox (D t) (fun _=>Iic z) (0+t • -v):=by
    filter_upwards [reg,eg] with t st eq
    have m:= (var_mark_law (D t) (y+t • v) [] (half_pos kp) (add_pos Kp (half_pos kp)) (eq ▸ st) 1).2
    rw [eq] at m;apply m.trans;unfold ddWord factorBox;congr 1;ext x;apply forall_congr';intro j
    simp only [Pi.add_apply,Pi.smul_apply,Pi.neg_apply,Pi.zero_apply,smul_eq_mul,Set.mem_Iic,y]
    constructor <;> intro h <;> linarith
  have Q:=P.congr_of_eventuallyEq e
  have smooth:ContDiffAt ℝ 1 (varMark []) (R,y):=(var_mark_law A y [] kp Kp sp 1).1
  have ds':HasDerivAt (fun t:ℝ=>(R+t • H,y+t • v)) (H,v) 0:=
    (show HasDerivAt (fun t:ℝ=>R+t • H) H 0 by simpa using ((hasDerivAt_id (0:ℝ)).smul_const H).const_add R).prodMk
    (show HasDerivAt (fun t:ℝ=>y+t • v) v 0 by simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y)
  have d:HasFDerivAt (varMark []) (fderiv ℝ (varMark []) (R,y)) (R+(0:ℝ) • H,y+(0:ℝ) • v):=by simpa using (smooth.differentiableAt le_rfl).hasFDerivAt
  have same:factorBox (D 0) (fun _=>Iic z)=factorBox A (fun _=>Iic z):=by
    obtain ⟨_,_,b⟩:=uniform_cov_box (p+1) kp Kp;funext x
    have t:=b (D 0) A (q0 ▸ sp) sp 0 le_rfl (fun i j=>by rw [q0];simp) (fun _=>Iic z) (fun _=>measurableSet_Iic) x
    simpa only [mul_zero,abs_nonpos_iff,sub_eq_zero] using t
  have f:=(HasFDerivAt.comp_hasDerivAt (f:=fun t:ℝ=>(R+t • H,y+t • v)) 0 d ds').unique Q
  simpa only [diagonalEmbed,R,y,locDrift,covBoundary,Matrix.of_apply,same,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib] using f

#print axioms price_vector_gradient
end SelfNormalized.EmpiricalPrice
