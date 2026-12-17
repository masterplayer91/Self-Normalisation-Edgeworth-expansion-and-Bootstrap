import PairedPowerTransform
open MeasureTheory Real Complex
noncomputable section
namespace SelfNormalized.EmpiricalCube

/-- Explicit central-frequency budget. The small parameter is β at least
1/n and in applications equals n⁻¹(1+E‖X‖⁴). The odd cubic coefficient
may be as large as sqrt β. -/
theorem paired_moment_budget {mpv mmv b k:ℂ} {r β K y:ℝ} (n:ℕ)(np:0<n)
    (kp:1≤K)(yp:1≤y)(bn:(n:ℝ)⁻¹≤β)
    (p:‖mpv-(1+b+k)‖≤r)(q:‖mmv-(1+b-k)‖≤r)
    (be:(n:ℝ)*‖b‖≤K*y^2)(ko:(n:ℝ)*‖k‖≤K*sqrt β*y^3)
    (re:(n:ℝ)*r≤K*β*y^4)(sm:16*K^2*β*y^6≤1) :
    ‖(mpv^n+mmv^n)/2-Complex.exp ((n:ℂ)*b)‖≤
      Real.exp ((n:ℂ)*b).re * ((20*Real.exp 1+1)*K^2*β*y^6):=by
  let D:=‖b‖+‖k‖+r
  let N:ℝ:=n
  have Np:0<N:=by dsimp [N];exact_mod_cast np
  have βp:0≤β:=(inv_pos.mpr Np).le.trans bn
  have k0:0≤K:=le_trans zero_le_one kp
  have y0:0≤y:=le_trans zero_le_one yp
  have rp:0≤r:=(norm_nonneg _).trans p
  have Dp:0≤D:=by dsimp [D];positivity
  change N⁻¹≤β at bn
  have Nβ:1≤N*β:=by simpa only [mul_inv_cancel₀ Np.ne'] using mul_le_mul_of_nonneg_left bn Np.le
  have Ksq:K≤K^2:=by nlinarith only [mul_le_mul_of_nonneg_left kp k0]
  have P23:y^2≤y^4:=pow_le_pow_right₀ yp (by norm_num)
  have P46:y^4≤y^6:=pow_le_pow_right₀ yp (by norm_num)
  have S0:0≤K*sqrt β*y^3:=by positivity
  have Q:(K*sqrt β*y^3)^2=K^2*β*y^6:=by rw [mul_pow,mul_pow,sq_sqrt βp];ring
  have Sm:K^2*β*y^6≤1/16:=by nlinarith only [sm]
  have odd:K*sqrt β*y^3≤1:=by nlinarith only [Q,Sm]
  have rv:K*β*y^4≤K^2*β*y^6:=mul_le_mul (mul_le_mul_of_nonneg_right Ksq βp) P46 (by positivity) (by positivity)
  have ky:1≤K*y^2:=one_le_mul_of_one_le_of_one_le kp (one_le_pow₀ yp)
  have d:N*D≤3*K*y^2:=by
    change N*‖b‖≤_ at be;change N*‖k‖≤_ at ko;change N*r≤_ at re
    dsimp [D];rw [mul_add,mul_add]
    nlinarith only [be,ko,odd,re,rv,Sm,ky]
  have d2:N*D^2≤9*K^2*β*y^4:=by
    have sq:=pow_le_pow_left₀ (mul_nonneg Np.le Dp) d 2
    have s:=mul_le_mul_of_nonneg_left Nβ (by positivity : 0≤9*K^2*y^4)
    apply (mul_le_mul_iff_of_pos_left Np).mp
    nlinarith only [sq,s]
  have nα:N*(r+D^2)≤10*K^2*β*y^6:=by
    have Y:=mul_le_mul_of_nonneg_left P46 (by positivity : 0≤9*K^2*β)
    change N*r≤_ at re
    nlinarith only [re,rv,d2,Y]
  have Dsmall:D≤1/2:=by
    have v:=mul_le_mul_of_nonneg_right Nβ (by positivity : 0≤3*K*y^2)
    have ex:3*K*β*y^2≤3*K^2*β*y^6:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Ksq (by norm_num : (0:ℝ)≤3)) βp) (P23.trans P46) (by positivity) (by positivity)
    apply (mul_le_mul_iff_of_pos_left Np).mp
    have s:3*K^2*β*y^6≤1/2:=by nlinarith only [Sm]
    calc
      _ ≤3*K*y^2:=d
      _ ≤N*(3*K*β*y^2):=by nlinarith only [v]
      _ ≤N*(1/2):=mul_le_mul_of_nonneg_left (ex.trans s) Np.le
  have aSmall:N*(r+D^2)≤1:=by nlinarith only [nα,Sm]
  have e:=paired_powers n p q Dsmall aSmall (ko.trans odd)
  have ks:=pow_le_pow_left₀ (mul_nonneg Np.le (norm_nonneg _)) ko 2
  rw [Q] at ks
  apply e.trans;apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have an:=mul_le_mul_of_nonneg_left nα (by positivity :(0:ℝ)≤2*Real.exp 1)
  change 2*Real.exp 1*(N*(r+D^2))+(N*‖k‖)^2≤_
  nlinarith only [ks,an]

#print axioms paired_moment_budget
end SelfNormalized.EmpiricalCube
