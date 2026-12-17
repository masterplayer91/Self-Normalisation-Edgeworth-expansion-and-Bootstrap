import BetaCritical
import SharpClass
namespace SelfNormalized.PropositionTwoEight
open Filter Real Set Specification BetaError DeletedGaussianTail
open scoped Topology
noncomputable section
/-- The same intensity works for every subcritical sequence and for the
critical sequence of sample sizes, dimensions and Gaussian quantiles. -/
theorem beta (s:ℕ)(hs:2≤s):
 ∃ L∈Ioo (0:ℝ) 1,∃ a:ℝ,0<a ∧
 (∀(N p:ℕ→ℕ)(x:ℕ→ℝ),Tendsto N atTop atTop→Tendsto p atTop atTop→
 (∀ᶠ n in atTop,(p n:ℝ)*Q (x n)=L)→
 Tendsto (fun n=>(ell (p n))^3/(N n:ℝ)) atTop (𝓝 0)→
 Tendsto (fun n=>|err s (N n) (p n) (x n)|/(wScale (N n) (p n))^s) atTop (𝓝 a)) ∧
 ∃(N p:ℕ→ℕ)(x:ℕ→ℝ)(c z:ℝ),StrictMono N ∧ Tendsto p atTop atTop ∧ 0<c ∧ 0<z ∧
 (∀ᶠ n in atTop,(p n:ℝ)*Q (x n)=L) ∧
 Tendsto (fun n=>log (p n:ℝ)/(N n:ℝ)^(1/3:ℝ)) atTop (𝓝 c) ∧
 Tendsto (fun n=>|err s (N n) (p n) (x n)|) atTop (𝓝 z):=by
 obtain ⟨L,hL,D,dn,T⟩:=asymptotic s hs
 refine ⟨L,hL,|D|,abs_pos.mpr dn,?_,BetaCritical.actual hs hL.1 dn T⟩
 intro N p x hn hp eq dim
 apply (subcritical T hs N p x hn hp (tendsto_const_nhds.congr' (eq.mono fun _ e=>e.symm)) dim).abs.congr'
 filter_upwards [hn.eventually_gt_atTop 0,hp.eventually_gt_atTop 0] with n n0 p0
 exact (abs_div _ _).trans (by rw [abs_of_pos (pow_pos (wp n0 p0) _)])
end
end SelfNormalized.PropositionTwoEight
#print axioms SelfNormalized.PropositionTwoEight.beta
#print axioms SelfNormalized.FractionalLower.lower
#print axioms SelfNormalized.SharpClass.lower
