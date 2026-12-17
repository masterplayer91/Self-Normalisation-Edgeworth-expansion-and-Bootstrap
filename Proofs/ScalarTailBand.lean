import ScalarTangentBands
noncomputable section
open MeasureTheory ProbabilityTheory Real Complex
open scoped NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ProjectionDisk OperatorCylinder ShiftedInversion
set_option maxHeartbeats 950000

theorem signed_damped {β x h a:ℝ} (h1:1≤h) (x0:0≤x) (xh:x≤h) (ah:|a|≤h) (sk:|β| *h^3≤1) (t:ℝ):
    ‖signedM β x (line a t)‖≤2*amplitude*Real.exp (a^2/2)*Real.exp (-t^2/4):=by
  let z:=line a t
  let Y:=1+|t|/h
  have hp:0<h:=by linarith
  have y1:1≤Y:=by dsimp [Y];linarith only [div_nonneg (abs_nonneg t) hp.le]
  have y0:0≤Y:=by linarith
  have hy:h*Y=h+|t|:=by dsimp [Y];field_simp
  have zz:‖z‖≤h*Y:=(Complex.norm_le_abs_re_add_abs_im z).trans (by simpa [z,hy] using add_le_add_right ah (|t|))
  have xx:x≤h*Y:=by rw [hy];linarith only [xh,abs_nonneg t]
  have c:‖z^3/6-(x:ℂ)*z^2/2‖≤(h*Y)^3:=by
    apply (norm_sub_le ..).trans;simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x0];norm_num
    have q:=mul_le_mul xx (pow_le_pow_left₀ (norm_nonneg _) zz 2) (sq_nonneg _) (mul_nonneg hp.le y0)
    have u:=pow_le_pow_left₀ (norm_nonneg _) zz 3
    have v:x*‖z‖^2≤(h*Y)^3:=q.trans_eq (by ring)
    calc _≤(h*Y)^3/6+(h*Y)^3/2:=add_le_add (div_le_div_of_nonneg_right u (by norm_num)) (div_le_div_of_nonneg_right v (by norm_num))
         _=(2/3:ℝ)*(h*Y)^3:=by ring
         _≤_:=mul_le_of_le_one_left (pow_nonneg (mul_nonneg hp.le y0) _) (by norm_num)
  have d:‖1+(β:ℂ)*(z^3/6-(x:ℂ)*z^2/2)‖≤2*Y^8:=by
    apply (norm_add_le ..).trans;rw [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have bb:=mul_le_mul_of_nonneg_left c (abs_nonneg β)
    have bs:=mul_le_mul_of_nonneg_right sk (pow_nonneg y0 3)
    have r:|β| *(h*Y)^3≤Y^3:=by rw [mul_pow,←mul_assoc];simpa using bs
    have k:=pow_le_pow_right₀ y1 (by decide:3≤8)
    exact (add_le_add (one_le_pow₀ y1 (n:=8)) ((bb.trans r).trans k)).trans_eq (by ring)
  have re:(z^2/2).re=(a^2-t^2)/2:=by simp [z,Complex.div_ofNat_re,sq,Complex.mul_re]
  have dd:=weighted_gaussian_damping t h1
  unfold signedM;change ‖cexp (z^2/2)*(1+(β:ℂ)*(z^3/6-(x:ℂ)*z^2/2))‖≤_
  rw [norm_mul,Complex.norm_exp,re]
  calc _ ≤ _ :=mul_le_mul_of_nonneg_left d (Real.exp_pos _).le
       _=(2*Real.exp (a^2/2))*(Y^8*Real.exp (-t^2/2)):=by rw [show (a^2-t^2)/2=a^2/2+-t^2/2 by ring,Real.exp_add];ring
       _≤_ :=(mul_le_mul_of_nonneg_left dd (by positivity:0≤2*Real.exp (a^2/2))).trans_eq (by dsimp [amplitude];ring)

theorem tangentM_at_real {p} (P:RowLaw p) (j:Fin p) (r τ x a:ℝ) (n:ℕ):
    ‖tangentM P j r τ x n (line a 0)‖=(∫y,Real.exp (a*tangentRow j r τ x y) ∂(P:Measure _))^n:=by
  unfold tangentM;simp only [line,Complex.ofReal_zero,zero_mul,add_zero,←Complex.ofReal_mul,←Complex.ofReal_exp,
    integral_complex_ofReal,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (show 0≤∫y,Real.exp (a*tangentRow j r τ x y) ∂(P:Measure _) from integral_nonneg fun y=>(Real.exp_pos _).le)]

theorem damped_tail {p n:ℕ} (P:RowLaw p) (j:Fin p) {q M τ b ρ₀ ρ r h x a β L:ℝ} (hn:0<n)
    (mom:momentBound P q M) (hq:2≤q) (ht:0<τ) (hb:0<b) (hρ₀:0≤ρ₀) (ρ0:0≤ρ) (hρ:ρ<1)
    (gap:projectedGap P 1 b ρ₀) (r0:0<r)
    (h1:1≤h) (x0:0≤x) (xh:x≤h) (ah:|a|≤h) (sk:|β| *h^3≤1)
    (budget:ρ₀+2*Real.exp (2*exponentBound {j} τ (fun _=>r*a) (fun _=> -(r^2)*a*x/2))*
        firstMomentBound {j} M (fun _=>r*a) (fun _=> -(r^2)*a*x/2)+2*(M/τ^q)≤ρ)
    (L0:0≤L)
    (at0:‖tangentM P j r τ x n (line a 0)-signedM β x (line a 0)‖≤Real.exp (a^2/2)*L) (t:ℝ):
    let N:=b^2/r^2
    let d:=(n:ℝ)*((1-ρ^2)/8)/N
    let c:=min (1/4) d
    ‖tangentM P j r τ x n (line a t)-signedM β x (line a t)‖≤
    Real.exp (a^2/2)*(L+4*amplitude)*Real.exp (-c*min (t^2) N):=by
  intro N d c
  have sg:=signed_damped h1 x0 xh ah sk t
  have sg0:=signed_damped h1 x0 xh ah sk 0
  simp only [zero_pow (by decide:2≠0),neg_zero,zero_div,Real.exp_zero,mul_one] at sg0
  have m0: (∫y,Real.exp (a*tangentRow j r τ x y) ∂(P:Measure _))^n≤Real.exp (a^2/2)*(L+2*amplitude):=by
    rw [←tangentM_at_real]
    calc _ = ‖(tangentM P j r τ x n (line a 0)-signedM β x (line a 0))+signedM β x (line a 0)‖:=by rw [sub_add_cancel]
         _ ≤ _ := (norm_add_le ..).trans ?_
    exact (add_le_add at0 sg0).trans_eq (by ring)
  have damp:=tangent_plateau P j hn mom hq ht hb hρ₀ ρ0 hρ gap r0 a x t budget
  change ‖tangentM P j r τ x n (line a t)‖≤_*Real.exp (-d*min (t^2) N) at damp
  have N0:0≤N:=by dsimp [N];positivity
  have s0:0≤min (t^2) N:=le_min (sq_nonneg _) N0
  have dw:-d*min (t^2) N≤ -c*min (t^2) N:=by apply mul_le_mul_of_nonneg_right _ s0;exact neg_le_neg (min_le_right ..)
  have w1:c*min (t^2) N≤t^2/4:=(mul_le_mul_of_nonneg_right (min_le_left ..) s0).trans ((mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num:0≤(1/4:ℝ))).trans_eq (by ring))
  have sw:=Real.exp_le_exp.mpr (show -t^2/4≤ -c*min (t^2) N by linarith only [w1])
  have amp:0≤amplitude:=by norm_num [amplitude]
  have mb:=mul_le_mul m0 (Real.exp_le_exp.mpr dw) (Real.exp_pos _).le (by positivity)
  have sb:=mul_le_mul_of_nonneg_left sw (by positivity:0≤2*amplitude*Real.exp (a^2/2))
  exact (norm_sub_le ..).trans ((add_le_add (damp.trans mb) (sg.trans sb)).trans_eq (by ring))
end SelfNormalized.ScalarTangent
