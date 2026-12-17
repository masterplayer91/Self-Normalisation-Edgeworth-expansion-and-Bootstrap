import ScalarSignedLog
import SignedExponential
noncomputable section
open Complex MeasureTheory Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder EndpointVariance
set_option maxHeartbeats 1000000

/-- Adaptive two-term scalar characteristic transform of the actual tangent
sum. Its two errors are the fractional moment cost and the square of original
skewness; the latter vanishes identically at zero skewness. -/
theorem scalar_signed_transform {p n:ℕ} (P:RowLaw p) (i:Fin p) {q M τ r h x:ℝ} (z:ℂ) (hn:0<n)
    (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (x0:0≤x) (xh:x≤h) (zh:|z.re|≤h) (hτ:r*h*τ=1)
    (nr:(n:ℝ)*r^2=1) :
    let Y:=1+|z.im|/h
    let γ:=∫y:Vec p,(y i)^3 ∂(P:Measure _)
    let C:=(24+136*Real.exp 2/24)*(1+M)
    let K:=1+|γ|
    let A:=1+C+2*K^2+2*C^2
    let D:=(r*h)^q*Y^8
    let skew:=(γ:ℂ)*(r:ℂ)*(z^3/6-(x:ℂ)*z^2/2)
    let W:Vec p→ℝ:=fun y=>truncate τ (y i)-x*r/2*((truncate τ (y i))^2-1)
    16*A*n*D≤1 → |γ| *r*(h*Y)^3≤1 →
    ‖(∫y,Complex.exp (z*(r:ℂ)*(W y:ℂ)) ∂(P:Measure (Vec p)))^n -
      Complex.exp (z^2/2)*(1+skew)‖ ≤
      Real.exp ((z.re^2-z.im^2)/2)*(2*Real.exp 1*A*n*D+γ^2*r^2*(h*Y)^6) :=by
  intro Y γ C K A D skew W cost sk1
  let U:=z*(r:ℂ)
  let B:=U^2/2+(U^3/6-(x:ℂ)*z^2*(r:ℂ)^3/2)*(γ:ℂ)
  have n1:1≤(n:ℝ):=by exact_mod_cast (show 1≤n by omega)
  have h0:0<h:=by linarith
  have M0:0≤M:=(integral_nonneg (fun y:Vec p=>rpow_nonneg (abs_nonneg (y i)) q)).trans (mom i).2
  have C0:0≤C:=by dsimp [C];positivity
  have K0:0≤K:=by dsimp [K];positivity
  have A1:1≤A:=by dsimp [A];linarith only [C0,sq_nonneg K,sq_nonneg C]
  have y1:1≤Y:=by dsimp [Y];linarith only [div_nonneg (abs_nonneg z.im) h0.le]
  have y0:0≤Y:=by linarith
  have D0:0≤D:=by unfold D;positivity
  have μ1:r*h≤1:=by nlinarith only [hτ,mul_le_mul_of_nonneg_left τ1 (mul_nonneg r0.le h0.le)]
  have d1:D≤1:=by nlinarith only [cost,mul_le_mul_of_nonneg_right A1 (mul_nonneg (Nat.cast_nonneg n) D0),
     mul_le_mul_of_nonneg_right n1 D0]
  have u4:(r*h*Y)^4≤D:=by
    dsimp [D];rw [mul_pow];apply mul_le_mul _ (pow_le_pow_right₀ y1 (by decide:4≤8)) (by positivity) (rpow_nonneg (by positivity) _)
    rw [←rpow_natCast (r*h) 4];exact rpow_le_rpow_of_exponent_ge (mul_pos r0 h0) μ1 (by exact_mod_cast q4)
  have small:r*h*Y≤1:=by
    by_contra notsmall
    have bad:=lt_of_not_ge notsmall
    exact (not_lt_of_ge (u4.trans d1)) (one_lt_pow₀ bad (by decide))
  have Yh:h*Y=h+|z.im|:=by dsimp [Y];field_simp
  have z1:‖z‖≤h*Y:=(Complex.norm_le_abs_re_add_abs_im z).trans (by rw [Yh];linarith only [zh])
  have xz:x≤h*Y:=xh.trans (by rw [Yh];linarith only [abs_nonneg z.im])
  have z3:‖z^3/6-(x:ℂ)*z^2/2‖≤(h*Y)^3:=by
    apply (norm_sub_le ..).trans
    simp only [norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x0]
    norm_num
    have zz:=mul_le_mul xz (pow_le_pow_left₀ (norm_nonneg _) z1 2) (sq_nonneg _) (mul_nonneg h0.le y0)
    have zz2:x*‖z‖^2≤(h*Y)^3:=zz.trans_eq (by ring)
    have zzz:=pow_le_pow_left₀ (norm_nonneg _) z1 3
    calc _ ≤ (h*Y)^3/6+(h*Y)^3/2 :=add_le_add (div_le_div_of_nonneg_right zzz (by norm_num)) (div_le_div_of_nonneg_right zz2 (by norm_num))
         _ = (2/3:ℝ)*(h*Y)^3:=by ring
         _ ≤ _ :=mul_le_of_le_one_left (pow_nonneg (mul_nonneg h0.le y0) _) (by norm_num)
  have sk:‖skew‖≤|γ| *r*(h*Y)^3:=by
    dsimp [skew];rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos r0]
    exact mul_le_mul_of_nonneg_left z3 (by positivity)
  have cast:(n:ℂ)*(r:ℂ)^2=1:=by exact_mod_cast nr
  have matchB:(n:ℂ)*B=z^2/2+skew:=by
    dsimp [B,U,skew]
    linear_combination ((z^2/2)+((γ:ℂ)*(r:ℂ)*(z^3/6-(x:ℂ)*z^2/2)))*cast
  have bbd:‖B‖≤K*(r*h*Y)^2:=by
    rw [show B = U^2/2 + (((r:ℂ)^3*(γ:ℂ))*(z^3/6-(x:ℂ)*z^2/2)) by dsimp [B,U];ring]
    apply (norm_add_le ..).trans
    simp only [U,norm_div,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos r0]
    norm_num
    have zz:=pow_le_pow_left₀ (norm_nonneg _) z1 2
    have b:=mul_le_mul_of_nonneg_left z3 (mul_nonneg (pow_nonneg r0.le 3) (abs_nonneg γ))
    have t:=mul_le_mul_of_nonneg_right small (sq_nonneg (r*h*Y))
    have tw:=mul_le_mul_of_nonneg_right t (abs_nonneg γ)
    have t2:(‖z‖*r)^2≤(r*h*Y)^2:=pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) r0.le) ((mul_le_mul_of_nonneg_right z1 r0.le).trans_eq (by ring)) 2
    have t3:r^3*|γ| *‖z^3/6-(x:ℂ)*z^2/2‖≤ |γ| *(r*h*Y)^2:=by
      calc _ ≤ _ := b
           _ = (r*h*Y)*(r*h*Y)^2*|γ| :=by ring
           _ ≤ _ := tw
           _ = _ := by ring
    unfold K
    have tt: (‖z‖*r)^2/2≤(r*h*Y)^2:=(half_le_self (sq_nonneg _)).trans t2
    exact (add_le_add tt t3).trans_eq (by ring)
  have rn:τ^(-q)=(r*h)^q:=by rw [rpow_neg (by linarith only [τ1]:0≤τ),←inv_rpow (by linarith only [τ1]:0≤τ),
    show τ⁻¹=r*h by exact (eq_inv_of_mul_eq_one_left hτ).symm]
  have dr:(24+136*Real.exp 2/24)*((1+M)*Y^8*τ^(-q))=C*D:=by rw [rn];dsimp [C,D];ring
  let T:=C*D+(‖B‖+C*D)^2
  have cd:0≤C*D:=mul_nonneg C0 D0
  have bd2:‖B‖^2≤K^2*D:=by
    apply (pow_le_pow_left₀ (norm_nonneg _) bbd 2).trans
    rw [mul_pow,←pow_mul];exact mul_le_mul_of_nonneg_left u4 (sq_nonneg _)
  have cd2:(C*D)^2≤C^2*D:=by rw [mul_pow];apply mul_le_mul_of_nonneg_left _ (sq_nonneg _);nlinarith only [mul_le_mul_of_nonneg_left d1 D0]
  have tbd:T≤A*D:=by
    dsimp [T,A];nlinarith only [D0,bd2,cd2,sq_nonneg (‖B‖-C*D)]
  have s0:(‖B‖+C*D)^2≤A*D:=by dsimp [T] at tbd;linarith
  have a0:0≤A:=by linarith
  have realcost:‖B‖+C*D≤1/2:=by
    have c:=mul_le_mul_of_nonneg_right n1 (mul_nonneg a0 D0)
    apply (sq_le_sq₀ (add_nonneg (norm_nonneg _) cd) (by norm_num :0≤(1/2:ℝ))).mp
    apply s0.trans
    have c':A*D≤(n:ℝ)*(A*D):=by simpa only [one_mul] using c
    have hyp:(n:ℝ)*(A*D)≤1/16:=(le_div_iff₀ (by norm_num)).mpr (by convert cost using 1 <;> ring)
    exact (c'.trans hyp).trans (by norm_num)
  obtain ⟨nz,lb⟩:=scalar_signed_log P i z hq q4 mom std τ1 r0 h1 x0 xh zh hτ (by rwa [dr])
  let mg:=(∫y,Complex.exp (z*(r:ℂ)*(W y:ℂ)) ∂(P:Measure (Vec p)))
  have mm:‖Complex.log mg-B‖≤T:=by
    change ‖Complex.log mg-B‖≤(24+136*Real.exp 2/24)*((1+M)*Y^8*τ^(-q))+(‖B‖+(24+136*Real.exp 2/24)*((1+M)*Y^8*τ^(-q)))^2 at lb
    rwa [dr] at lb
  have tr:=adaptive_row_nfold n mg B (z^2/2) skew nz matchB mm
    (by nlinarith only [mul_le_mul_of_nonneg_left tbd (Nat.cast_nonneg n),cost]: (n:ℝ)*T≤1) (sk.trans sk1)
  rw [Complex.div_ofNat_re,show (z^2).re=z.re^2-z.im^2 by simp [pow_two,Complex.mul_re]] at tr
  apply tr.trans;apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have t:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left tbd (Nat.cast_nonneg n)) (show 0≤2*Real.exp 1 by positivity)
  have k2:=pow_le_pow_left₀ (norm_nonneg _) sk 2
  rw [mul_pow,mul_pow,sq_abs,←pow_mul] at k2
  exact (add_le_add t k2).trans_eq (by ring)
end SelfNormalized.CutProjection
