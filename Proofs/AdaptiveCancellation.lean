import ScalarSignedTransform
open Real Filter
noncomputable section
namespace SelfNormalized.AdaptiveMarks
set_option maxHeartbeats 600000
theorem square_mark_envelope (u:ℝ):u^2*exp |u|≤4*(exp (2*u)+exp (-(2*u))-2) := by
  have pos (v:ℝ) (v0:0≤v): v^2*exp v≤4*(exp (2*v)+exp (-(2*v))-2) := by
    have d : v/2 ≤ exp (v/2)-exp (-(3*v/2)) := by
      linarith [add_one_le_exp (v/2),exp_le_one_iff.mpr (by linarith : -(3*v/2)≤0)]
    have lower:=mul_le_mul_of_nonneg_left d (exp_pos (v/2)).le
    rw [mul_sub,←exp_add,←exp_add,show v/2+v/2=v by ring,show v/2+-(3*v/2)= -v by ring] at lower
    have sq:=pow_le_pow_left₀ (mul_nonneg (exp_pos _).le (by linarith : 0≤v/2)) lower 2
    have e2:exp (v/2)^2=exp v := by rw [pow_two,←exp_add];congr 1;ring
    have e1:exp v^2=exp (2*v):=by rw [pow_two,←exp_add];congr 1;ring
    have en:exp (-v)^2=exp (-(2*v)):=by rw [pow_two,←exp_add];congr 1;ring
    have both:exp v*exp (-v)=1:=by rw [←exp_add];simp
    rw [mul_pow,e2,sub_sq,e1,en] at sq
    nlinarith only [sq,both]
  rcases le_or_gt 0 u with u0|u0
  · rw [abs_of_nonneg u0];exact pos u u0
  · have h:=pos (-u) (by linarith)
    rw [abs_of_nonpos u0.le];simpa only [neg_sq,mul_neg,neg_neg,add_comm (exp (-(2*u)))] using h

private theorem exp_remainder {v L e w:ℝ} (err:|v-L|≤e) (sk:|L|≤w) (e1:e≤1) (w1:w≤1) :
    |exp v-1-L|≤2*exp 1*e+w^2 := by
  have ev:=Complex.norm_exp_sub_one_le (x:=((v-L:ℝ):ℂ)) (by rw [Complex.norm_real,Real.norm_eq_abs];exact err.trans e1)
  have ec:=Complex.norm_exp_sub_one_sub_id_le (x:=(L:ℂ)) (by simpa [Real.norm_eq_abs] using sk.trans w1)
  have ev':|exp (v-L)-1|≤2*|v-L|:=by
    simpa only [←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using ev
  have ec':|exp L-1-L|≤|L|^2:=by
    simpa only [←Complex.ofReal_exp,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] using ec
  have E:exp L≤exp 1:=exp_le_exp.mpr ((le_abs_self L).trans (sk.trans w1))
  have eq:exp v-1-L = exp L*(exp (v-L)-1)+(exp L-1-L) :=by rw [mul_sub,←exp_add,show L+(v-L)=v by ring];ring
  rw [eq];apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos (exp_pos _)]
  have Z:=mul_le_mul E (ev'.trans (mul_le_mul_of_nonneg_left err (by norm_num))) (abs_nonneg _) (exp_pos _).le
  linarith only [Z,ec',pow_le_pow_left₀ (abs_nonneg L) sk 2,show exp 1*(2*e)=2*exp 1*e by ring]

def blockFactor (k l:ℕ) (z1 z0 c:ℝ):=z1^k*z0^l/exp ((k+l:ℕ)*c)

/-- A real cubic expansion for a genuinely heterogeneous pair of iid blocks. -/
theorem block_linear (k l:ℕ) {z0 z1 c v0 v1 e w:ℝ} (p0:0<z0) (p1:0<z1)
    (b0:|log z0-c-v0|≤e) (b1:|log z1-c-v1|≤e) (s0:|v0|≤w) (s1:|v1|≤w)
    (es:((k+l:ℕ):ℝ)*e≤1) (ws:((k+l:ℕ):ℝ)*w≤1) :
    |blockFactor k l z1 z0 c-1-((k:ℝ)*v1+(l:ℝ)*v0)|≤2*exp 1*(((k+l:ℕ):ℝ)*e)+(((k+l:ℕ):ℝ)*w)^2 :=by
  let v:=(k:ℝ)*log z1+(l:ℝ)*log z0-((k+l:ℕ):ℝ)*c
  have zz:blockFactor k l z1 z0 c=exp v:=by unfold blockFactor v;rw [exp_sub,exp_add,exp_nat_mul (log z1) k,exp_nat_mul (log z0) l,exp_log p0,exp_log p1]
  rw [zz];apply exp_remainder _ _ es ws
  · rw [show v-((k:ℝ)*v1+(l:ℝ)*v0)=(k:ℝ)*(log z1-c-v1)+(l:ℝ)*(log z0-c-v0) by dsimp [v];push_cast;ring]
    apply (abs_add_le ..).trans;simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)];push_cast
    nlinarith only [mul_le_mul_of_nonneg_left b0 (Nat.cast_nonneg l),mul_le_mul_of_nonneg_left b1 (Nat.cast_nonneg k)]
  · apply (abs_add_le ..).trans;simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) l)]
    push_cast;nlinarith only [mul_le_mul_of_nonneg_left s0 (Nat.cast_nonneg l),mul_le_mul_of_nonneg_left s1 (Nat.cast_nonneg k)]

/-- Both true scalar square-source factors enter their symmetric second difference;
the full row skew is allowed, and the affine offsets cancel before bounding. -/
theorem symmetric_blocks (k l:ℕ) {zp zm z c v d e w:ℝ} (p0:0<z) (pp:0<zp) (pm:0<zm)
    (c0:|log z-c-v|≤e) (cP:|log zp-c-(v+d)|≤e) (cM:|log zm-c-(v-d)|≤e)
    (v0:|v|≤w) (vP:|v+d|≤w) (vM:|v-d|≤w)
    (es:((k+l:ℕ):ℝ)*e≤1) (ws:((k+l:ℕ):ℝ)*w≤1) :
    blockFactor k l zp z c+blockFactor k l zm z c-2*blockFactor k l z z c ≤
     4*(2*exp 1*(((k+l:ℕ):ℝ)*e)+(((k+l:ℕ):ℝ)*w)^2) :=by
  have H0:=abs_le.mp (block_linear k l p0 p0 c0 c0 v0 v0 es ws)
  have Hp:=abs_le.mp (block_linear k l p0 pp c0 cP v0 vP es ws)
  have Hm:=abs_le.mp (block_linear k l p0 pm c0 cM v0 vM es ws)
  nlinarith only [H0.1,Hp.2,Hm.2]
end SelfNormalized.AdaptiveMarks
end
