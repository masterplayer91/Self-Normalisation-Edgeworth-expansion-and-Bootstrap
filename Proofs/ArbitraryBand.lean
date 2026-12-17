import EmpiricalGroupSmoothing
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary.AnyBand

private theorem weighted_exp (k s:ℕ){t x c:ℝ}(tp:1≤t)(xp:0≤x)(cp:0<c)(xs:t≤x^s):
    (1+t)^k*exp (-c*x)≤2^k*((s*k).factorial:ℝ)/c^(s*k):=by
  have a:(1+t)^k≤(2:ℝ)^k*x^(s*k):=by
    rw [pow_mul,←mul_pow];apply pow_le_pow_left₀ (by linarith) _ k;linarith
  have b:=Real.pow_div_factorial_le_exp (c*x) (mul_nonneg cp.le xp) (s*k)
  have f:0<((s*k).factorial:ℝ):=by positivity
  have pos:0<c^(s*k):=by positivity
  apply (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans
  rw [show -c*x= -(c*x) by ring,Real.exp_neg]
  apply (le_div_iff₀ pos).2
  have bf: (c*x)^(s*k) ≤exp (c*x)*((s*k).factorial:ℝ):=(div_le_iff₀ f).1 b
  rw [mul_pow] at bf
  calc (2:ℝ)^k*x^(s*k)*(exp (c*x))⁻¹*c^(s*k)=2^k*((c^(s*k)*x^(s*k))*(exp (c*x))⁻¹):=by ring
       _≤2^k*((exp (c*x)*((s*k).factorial:ℝ))*(exp (c*x))⁻¹):=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bf (by positivity)) (by positivity)
       _=_:=by field_simp

set_option maxHeartbeats 800000 in
/-- Uniform polynomial domination of the three Fourier regions, including
frequencies beyond the finite empirical band. The smoothing scale is τ n⁻ᵛ for each fixed integer v ≥ 0. -/
theorem scalar_uniform_envelope (k v:ℕ){c b α τ:ℝ}(cp:0<c)(bp:0<b)(ap:0<α)(zp:0<τ):
    ∃C:ℝ,0<C ∧ ∀(n m h t:ℝ),1≤n→α*n≤m→0<h→n*h^2=1→0≤t→
    (1+t)^k*(exp (-((τ/n^v)^2*t^2)/2)*
      (if h*t≤n^(v+1) then exp (-c*m*min (h^2*t^2) (b^2)) else 1))≤C:=by
  let A(l:ℕ)(v:ℝ):=(2:ℝ)^k*((l*k).factorial:ℝ)/v^(l*k)
  let a:=c*α;let d:=c*α*b^2;let z:=τ^2/2
  refine ⟨2^k+A 1 a+A (v+2) d+A (v+1) z,by dsimp [A,a,d,z];positivity,?_⟩
  intro n m h t np mlo hp hs tp
  have npos:0<n:=lt_of_lt_of_le zero_lt_one np
  have mp:0≤m:=(mul_pos ap npos).le.trans mlo
  have hh:h≤1:=by nlinarith only [hs,mul_le_mul_of_nonneg_right np (sq_nonneg h),hp.le,sq_nonneg (h-1)]
  have nh:1≤n*h:=by rw [←hs];apply mul_le_mul_of_nonneg_left _ npos.le;nlinarith
  have a0:0<a:=mul_pos cp ap;have d0:0<d:=mul_pos (mul_pos cp ap) (sq_pos_of_pos bp)
  have z0:0<z:=by dsimp [z];positivity
  have ps(l:ℕ)(v:ℝ)(ha:0<v):0≤A l v:=by dsimp [A];positivity
  let r:=exp (-((τ/n^v)^2*t^2)/2)
  have rp:0≤r:=(exp_pos _).le
  have r1:r≤1:=exp_le_one_iff.mpr (by apply div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg (sq_nonneg _) (sq_nonneg _))) (by norm_num))
  have e1:exp (-c*m*min (h^2*t^2) (b^2))≤1:=exp_le_one_iff.mpr (by
    have au:0≤min (h^2*t^2) (b^2):=le_min (by positivity) (sq_nonneg _)
    nlinarith only [mul_nonneg (mul_nonneg cp.le mp) au])
  have add0:2^k≤(2:ℝ)^k+A 1 a+A (v+2) d+A (v+1) z:=by linarith [ps 1 a a0,ps (v+2) d d0,ps (v+1) z z0]
  have add1:A 1 a≤(2:ℝ)^k+A 1 a+A (v+2) d+A (v+1) z:=by linarith [ps (v+2) d d0,ps (v+1) z z0,(show 0≤(2:ℝ)^k by positivity)]
  have add6:A (v+2) d≤(2:ℝ)^k+A 1 a+A (v+2) d+A (v+1) z:=by linarith [ps 1 a a0,ps (v+1) z z0,(show 0≤(2:ℝ)^k by positivity)]
  have add5:A (v+1) z≤(2:ℝ)^k+A 1 a+A (v+2) d+A (v+1) z:=by linarith [ps (v+2) d d0,ps 1 a a0,(show 0≤(2:ℝ)^k by positivity)]
  change (1+t)^k*(r*(if h*t≤n^(v+1) then _ else _))≤_
  by_cases small:t≤1
  · apply le_trans _ add0
    have inner:(if h*t≤n^(v+1) then exp (-c*m*min (h^2*t^2) (b^2)) else 1)≤1:=by split <;> first | exact e1 | exact le_rfl
    have br:=mul_le_mul_of_nonneg_left inner rp
    rw [mul_one] at br
    simpa only [mul_one] using mul_le_mul (pow_le_pow_left₀ (by positivity:0≤1+t) (show 1+t≤2 by linarith) k) (br.trans r1) (by split <;> positivity) (by positivity)
  have t1:1≤t:=(lt_of_not_ge small).le
  by_cases inside:h*t≤n^(v+1)
  · rw [if_pos inside]
    have mulR(x:ℝ)(xp:0≤x):(1+t)^k*(r*x)≤(1+t)^k*x:=by
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using mul_le_mul_of_nonneg_right r1 xp) (by positivity)
    apply (mulR _ (exp_pos _).le).trans
    rcases le_total (h^2*t^2) (b^2) with band|band
    · rw [min_eq_left band]
      have ms:α≤m*h^2:=by calc α=α*(n*h^2):=by rw [hs,mul_one]
                                _≤m*h^2:=by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right mlo (sq_nonneg _)
      have tail:exp (-c*m*(h^2*t^2))≤exp (-a*t^2):=by
        apply exp_le_exp.mpr;dsimp [a]
        nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ms cp.le) (sq_nonneg t)]
      apply (mul_le_mul_of_nonneg_left tail (by positivity:0≤(1+t)^k)).trans
      exact (weighted_exp k 1 t1 (sq_nonneg _) a0 (by simpa only [pow_one] using (show t≤t^2 by nlinarith))).trans add1
    · rw [min_eq_right band]
      have tail:exp (-c*m*b^2)≤exp (-d*n):=by apply exp_le_exp.mpr;dsimp [d];nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left mlo cp.le) (sq_nonneg b)]
      apply (mul_le_mul_of_nonneg_left tail (by positivity:0≤(1+t)^k)).trans
      have vt:t≤n^(v+2):=by rw [pow_succ n (v+1)];nlinarith only [mul_le_mul_of_nonneg_right nh tp,mul_le_mul_of_nonneg_left inside npos.le]
      exact (weighted_exp k (v+2) t1 npos.le d0 vt).trans add6
  · rw [if_neg inside,mul_one]
    have big:n^(v+1)≤t:=by
      have hu:h*t≤t:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right hh tp
      exact (lt_of_not_ge inside).le.trans hu
    let x:=t^2/(n^v)^2
    have amp:(τ/n^v)^2*t^2/2=z*x:=by dsimp [z,x];field_simp;ring
    have tpow:t≤x^(v+1):=by
      dsimp [x];rw [div_pow,le_div_iff₀ (by positivity)]
      have pp:((n^v)^2)^(v+1)=(n^(v+1))^(2*v):=by simp only [←pow_mul];congr 1;ring
      have e:=pow_le_pow_left₀ (by positivity:0≤n^(v+1)) big (2*v)
      rw [pp];apply (mul_le_mul_of_nonneg_left e tp).trans
      have grow:t^(2*v+1)≤t^(2*(v+1)):=pow_le_pow_right₀ t1 (by omega)
      simpa only [←pow_mul,pow_succ t (2*v),mul_comm t] using grow
    have rr:r=exp (-z*x):=by dsimp [r];rw [show -((τ/n^v)^2*t^2)/2= -((τ/n^v)^2*t^2/2) by ring,amp];ring_nf
    rw [rr]
    exact (weighted_exp k (v+1) t1 (show 0≤x by dsimp [x];positivity) z0 tpow).trans add5
end SelfNormalized.EmpiricalOrdinary.AnyBand
