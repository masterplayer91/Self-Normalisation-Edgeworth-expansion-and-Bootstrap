import PoissonJet
namespace SelfNormalized.PoissonLimit
open Filter Real Polynomial Finset Set PoissonJet CriticalProducts
open scoped Topology
noncomputable section
theorem limit (s:ℕ) (p:ℕ→ℕ) (q:ℕ→ℝ) (P:ℕ→Polynomial ℝ) (B:Polynomial ℝ) {L:ℝ}
 (hp:Tendsto p atTop atTop) (zero:∀n,(P n).coeff 0=0)
 (hP:∀j,Tendsto (fun n=>(P n).coeff j) atTop (𝓝 (B.coeff j)))
 (qp:∀ᶠ n in atTop,0<q n) (hq:Tendsto (fun n=>(p n:ℝ)*q n) atTop (𝓝 L)):
 Tendsto (fun n=>((C (q n)*P n+C (1-q n))^(p n)).coeff s) atTop
 (𝓝 (exp (-L)*(extract s B).eval L)):=by
 have np:= (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hp
 have small:Tendsto q atTop (𝓝 0):=by
   apply (hq.div_atTop np).congr'
   filter_upwards [hp.eventually_gt_atTop 0] with n pn
   change _/(p n:ℝ)=_
   have nz:(p n:ℝ)≠0:=by exact_mod_cast pn.ne'
   field_simp
 have part(k:ℕ):Tendsto (fun n=>(Nat.choose (p n) k:ℝ)*(q n)^k*(1-q n)^(p n-k)*(P n^k).coeff s)
     atTop (𝓝 ((1/(k.factorial:ℝ))*L^k*exp (-L)*(B^k).coeff s)):=by
   have lower:Tendsto (fun n=>((p n-k:ℕ):ℝ)*q n) atTop (𝓝 L):=by
     have h:=hq.sub (small.const_mul (k:ℝ));rw [mul_zero,sub_zero] at h
     apply h.congr'
     filter_upwards [hp.eventually_ge_atTop k] with n pn
     rw [Nat.cast_sub pn];ring
   have rr:=independent_rare_limit _ _ small qp lower
   have H:=(((choose_limit p hp k).mul (hq.pow k)).mul rr).mul (powers P B hP k s)
   apply H.congr'
   filter_upwards [hp.eventually_gt_atTop 0] with n pn
   have nz:(p n:ℝ)≠0:=by exact_mod_cast pn.ne'
   rw [mul_pow];field_simp [nz];ring
 have H:=tendsto_finset_sum (range (s+1)) (fun k _=>part k)
 have E:(∑k∈range (s+1),1/(k.factorial:ℝ)*L^k*exp (-L)*(B^k).coeff s)=exp (-L)*(extract s B).eval L:=by
   simp only [extract,eval_finset_sum,eval_monomial,Finset.mul_sum]
   apply sum_congr rfl;intro k _;ring
 rw [E] at H
 apply H.congr'
 filter_upwards [hp.eventually_ge_atTop s] with n pn
 exact (binomial (p n) s pn (q n) (P n) (zero n)).symm

theorem intensity {s:ℕ} {B:Polynomial ℝ} (b0:B.coeff 0=0) (b1:B.coeff 1≠0):
 ∃L∈Ioo (0:ℝ) 1, exp (-L)*(extract s B).eval L≠0:=by
 have nz:extract s B≠0:=by
   intro z
   have h:=top (s:=s) B b0
   rw [z,coeff_zero] at h
   exact (div_ne_zero (pow_ne_zero _ b1) (by exact_mod_cast Nat.factorial_ne_zero s)) h.symm
 by_contra! all
 apply Ioo_infinite (show (0:ℝ)<1 by norm_num)
 apply (finite_setOf_isRoot nz).subset
 intro L hL
 exact (mul_eq_zero.mp (all L hL)).resolve_left (exp_pos _).ne'
end
end SelfNormalized.PoissonLimit
#print axioms SelfNormalized.PoissonLimit.limit
