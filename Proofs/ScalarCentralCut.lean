import AdaptiveDamping
noncomputable section
open Filter Real
open scoped Topology
namespace SelfNormalized.ScalarTangent
open CutProjection
set_option maxHeartbeats 1200000

/-- The central cutoff is the 16th root of the adaptive raw cutoff. The middle-band cost
is bounded by the fractional moment budget without a logarithmic loss. -/
theorem central_cut {q A K c:ℝ} (q3:3≤q) (q4:q≤4) (A1:1≤A) (K1:1≤K) (cp:0<c):
    ∃η U:ℝ,0<η ∧ 0<U ∧ ∀ᶠ τ:ℝ in atTop,∀ {n r h γ:ℝ}, 1≤n → 0<r → 1≤h → n*r^2=1 → r*h*τ=1 →
    |γ|≤K  →  n*τ^(-q)≤η  →  |γ| *r*h^3≤η  →
    ∃T:ℝ,0≤T ∧ 16*A*n*((r*h)^q*(1+T/h)^8)≤1 ∧ |γ| *r*(h*(1+T/h))^3≤1 ∧
       exp (-(c/2)*T^2)≤U*(n*τ^(-q)):=by
  let η:ℝ:=1/(16384*A)
  let U:ℝ:=(Nat.factorial 32:ℝ)/(c/2)^32
  have Ap:0<A:=by linarith
  have Kp:0<K:=by linarith
  have ep:0<η:=by dsimp [η];positivity
  refine ⟨η,U,ep,by dsimp [U];positivity,?_⟩
  let W:=max (16384*A) (16*K)
  have w1:1≤W:=by dsimp [W];linarith only [A1,le_max_left (16384*A) (16*K)]
  filter_upwards [eventually_ge_atTop (W^16)] with τ τbig
  intro n r h γ n1 r0 h1 nr rt g lam sk
  have h0:0<h:=by linarith
  have τ1:1≤τ:=(one_le_pow₀ w1).trans τbig
  have tp:0<τ:=by linarith
  let T:=τ^(1/16:ℝ)
  have t0:0<T:=rpow_pos_of_pos tp _
  have t16:T^16=τ:=by dsimp [T];rw [←rpow_natCast (τ^(1/16:ℝ)) 16,←rpow_mul tp.le];norm_num
  have wt:W≤T:=by
    apply (pow_le_pow_iff_left₀ (by linarith) t0.le (by decide:16≠0)).mp
    rwa [t16]
  have t1:1≤T:=w1.trans wt
  have rl:r*τ≤1:=by simpa only [mul_one] using ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 r0.le) tp.le).trans_eq rt)
  have r1:r≤1:=(le_mul_of_one_le_right r0.le τ1).trans rl
  have rq:r^q≤r^3:=by rw [←rpow_natCast r 3];exact rpow_le_rpow_of_exponent_ge r0 r1 q3
  have nrq:n*r^q≤r:= (mul_le_mul_of_nonneg_left rq (by linarith)).trans_eq (by rw [show n*r^3=(n*r^2)*r by ring,nr,one_mul])
  have τq:(r*h)^q=τ^(-q):=by rw [rpow_neg tp.le,←inv_rpow tp.le,←eq_inv_of_mul_eq_one_left rt]
  have ls:=adaptive_cost_split h1 (by linarith only [q4]:q≤8) t0.le
  have ca:=mul_le_mul_of_nonneg_left ls (show 0≤n*r^q by positivity)
  have raw:n*((r*h)^q*(1+T/h)^8)≤256*(n*τ^(-q)+r*T^8):=by
    have k:=mul_le_mul_of_nonneg_right nrq (pow_nonneg t0.le 8)
    rw [←τq,mul_rpow r0.le h0.le]
    nlinarith only [ca,k]
  have eA:16384*A*η=1:=by dsimp [η];field_simp
  have extra:16384*A*(r*T^8)≤1:=by
    have aT:16384*A≤T:= (le_max_left ..).trans wt
    have s:=mul_le_mul_of_nonneg_right aT (mul_nonneg r0.le (pow_nonneg t0.le 8))
    have grow:=pow_le_pow_right₀ t1 (by decide:9≤16)
    calc _≤_:=s
         _=r*T^9:=by ring
         _≤r*T^16:=mul_le_mul_of_nonneg_left grow r0.le
         _≤1:=by rwa [t16]
  have e1:η≤1/8:=by dsimp [η];rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith only [A1]
  have frac:=mul_le_mul_of_nonneg_left lam (by positivity:0≤16384*A)
  have line0:=mul_le_mul_of_nonneg_left raw (by positivity:0≤16*A)
  have lsq:16*A*n*((r*h)^q*(1+T/h)^8)≤1:=by nlinarith only [line0,extra,frac,eA]
  have extra2:16*K*(r*T^3)≤1:=by
    have aT:16*K≤T:=(le_max_right ..).trans wt
    calc _≤T*(r*T^3):=mul_le_mul_of_nonneg_right aT (by positivity)
         _=r*T^4:=by ring
         _≤r*T^16:=mul_le_mul_of_nonneg_left (pow_le_pow_right₀ t1 (by decide:4≤16)) r0.le
         _≤1:=by rwa [t16]
  have fq: (h+T)^3≤4*(h^3+T^3):=by nlinarith only [mul_nonneg (add_nonneg h0.le t0.le) (sq_nonneg (h-T))]
  have gT:=mul_le_mul_of_nonneg_right g (mul_nonneg r0.le (pow_nonneg t0.le 3))
  have cost2:|γ| *r*(h*(1+T/h))^3≤1:=by
    rw [show h*(1+T/h)=h+T by field_simp]
    have bb:=mul_le_mul_of_nonneg_left fq (mul_nonneg (abs_nonneg γ) r0.le)
    nlinarith only [bb,extra2,gT,sk,e1]
  have central:=Real.pow_div_factorial_le_exp ((c/2)*T^2) (by positivity) 32
  have cen: exp (-(c/2)*T^2)≤U/τ^4:=by
    rw [neg_mul,exp_neg,le_div_iff₀ (pow_pos tp 4),←div_eq_inv_mul,div_le_iff₀ (exp_pos _)]
    have p:(c/2)^32*τ^4=(c/2*T^2)^32:=by rw [←t16];ring
    apply (mul_le_mul_iff_of_pos_left (pow_pos (half_pos cp) 32)).mp
    calc (c/2)^32*τ^4=(c/2*T^2)^32:=p
         _≤exp (c/2*T^2)*(Nat.factorial 32:ℝ):=(div_le_iff₀ (by positivity)).mp central
         _=(c/2)^32*(U*exp (c/2*T^2)):=by dsimp [U];field_simp;ring
  have ord:τ^q≤τ^4:=by rw [←rpow_natCast τ 4];exact rpow_le_rpow_of_exponent_le τ1 q4
  have prop:τ^(-4:ℝ)≤τ^(-q):=rpow_le_rpow_of_exponent_le τ1 (by linarith)
  have inv:1/τ^4≤n*τ^(-q):=by
    have u:1/τ^4≤τ^(-q):=by rw [rpow_neg tp.le,one_div];exact inv_anti₀ (rpow_pos_of_pos tp _) ord
    exact u.trans (le_mul_of_one_le_left (rpow_nonneg tp.le _) n1)
  have U0:0≤U:=by unfold U;positivity
  exact ⟨T,t0.le,lsq,cost2,cen.trans (by rw [div_eq_mul_one_div U];exact mul_le_mul_of_nonneg_left inv U0)⟩
end SelfNormalized.ScalarTangent
