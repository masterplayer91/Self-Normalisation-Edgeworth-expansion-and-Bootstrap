import BetaProductJet
import BetaCubic
namespace SelfNormalized.PoissonJet
open Filter Real Polynomial Finset Set
open scoped Topology
noncomputable section
theorem choose_limit (p:ℕ→ℕ) (hp:Tendsto p atTop atTop) (k:ℕ):
 Tendsto (fun n=>(Nat.choose (p n) k:ℝ)/(p n:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))):=by
 have d(j:ℕ):Tendsto (fun n=>(Nat.descFactorial (p n) j:ℝ)/(p n:ℝ)^j) atTop (𝓝 1):=by
   induction j with
   | zero=>simp
   | succ j ih=>
     have h:=((tendsto_natCast_atTop_atTop (R:=ℝ)).comp hp).inv_tendsto_atTop.const_mul (j:ℝ)
     have H:=(h.const_sub 1).mul ih
     simp only [mul_zero,sub_zero,one_mul] at H
     apply H.congr'
     filter_upwards [hp.eventually_ge_atTop j,hp.eventually_gt_atTop 0] with n ge po
     have pp:0<(p n:ℝ):=by exact_mod_cast po
     simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub ge,pow_succ]
     dsimp only [Pi.inv_apply,Function.comp_apply];field_simp [pp.ne'] <;> ring_nf <;> simp
 apply ((d k).div_const (k.factorial:ℝ)).congr'
 filter_upwards [hp.eventually_gt_atTop 0] with n pn
 have nzp:(p n:ℝ)≠0:=by exact_mod_cast pn.ne'
 simp only [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
 have nz:(k.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero k
 field_simp [nz,nzp];ring

def extract (s:ℕ) (B:Polynomial ℝ):Polynomial ℝ:=
 ∑k∈range (s+1),monomial k ((B^k).coeff s/(k.factorial:ℝ))
theorem top {s:ℕ} (B:Polynomial ℝ) (b0:B.coeff 0=0):
 (extract s B).coeff s = (B.coeff 1)^s/(s.factorial:ℝ):=by
 have E:X*B.divX=B:=by simpa only [b0,map_zero,add_zero] using X_mul_divX_add B
 have c:(B^s).coeff s=(B.coeff 1)^s:=by
   have cc:(X^s*B.divX^s).coeff s=(B.divX^s).coeff 0:=by simpa using coeff_X_pow_mul (B.divX^s) s 0
   calc (B^s).coeff s=(X^s*B.divX^s).coeff s:=by rw [←mul_pow,E]
        _ = _ := by rw [cc,coeff_zero_eq_eval_zero,eval_pow,←coeff_zero_eq_eval_zero,coeff_divX]
 simp [extract,finset_sum_coeff,coeff_monomial,c]
theorem powers (P:ℕ→Polynomial ℝ) (B:Polynomial ℝ) (h:∀j,Tendsto (fun n=>(P n).coeff j) atTop (𝓝 (B.coeff j)))
 (k j:ℕ):Tendsto (fun n=>(P n^k).coeff j) atTop (𝓝 ((B^k).coeff j)):=by
 induction k generalizing j with
 | zero=>simp
 | succ k ih=>
   simpa only [pow_succ,coeff_mul] using tendsto_finset_sum (antidiagonal j)
     (fun t _=>(ih t.1).mul (h t.2))
theorem vanish (P:Polynomial ℝ) (z:P.coeff 0=0) {j k:ℕ} (jk:j<k):(P^k).coeff j=0:=by
 have E:X*P.divX=P:=by simpa only [z,map_zero,add_zero] using X_mul_divX_add P
 rw [←E,mul_pow,coeff_X_pow_mul',if_neg (by omega)]

theorem binomial (p s:ℕ) (sp:s≤p) (q:ℝ) (P:Polynomial ℝ) (z:P.coeff 0=0):
 ((C q*P+C (1-q))^p).coeff s=∑k∈range (s+1),
   (p.choose k:ℝ)*q^k*(1-q)^(p-k)*(P^k).coeff s:=by
 rw [add_pow,finset_sum_coeff]
 have e(k:ℕ): (((C q*P)^k*C (1-q)^(p-k)*(p.choose k:Polynomial ℝ)).coeff s)=(p.choose k:ℝ)*q^k*(1-q)^(p-k)*(P^k).coeff s :=by
   rw [mul_pow,←C_pow,←C_pow,←map_natCast C]
   rw [show C (q^k)*P^k*C ((1-q)^(p-k))*C (p.choose k:ℝ)=C ((p.choose k:ℝ)*q^k*(1-q)^(p-k))*P^k by simp only [map_mul];ring,coeff_C_mul]
 simp_rw [e]
 symm
 apply sum_subset (range_mono (by omega))
 intro k _ hk
 simp [vanish P z (show s<k by have :=mt Finset.mem_range.mpr hk;omega)]
end
end SelfNormalized.PoissonJet
#print axioms SelfNormalized.PoissonJet.binomial
