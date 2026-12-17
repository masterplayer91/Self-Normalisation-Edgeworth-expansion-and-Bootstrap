import ScalarUnsmoothed
import AdaptiveGauges
noncomputable section
namespace SelfNormalized.ScalarTangent
open Real Deletion AdaptiveMarks
open scoped BigOperators

def bandK (c b:ℝ):ℝ:=c*b^2/8
def bandwidth (g m:ℝ):ℝ:=exp (-(g*m))
def bandShift (g m:ℝ):ℝ:=exp (-(g*m)/2)
def bandStart (g:ℝ):ℝ:=max 1 (sqrt (8/g))

theorem bandwidthGeometry {m r h τ x g:ℝ}(m1:1≤m)(rp:0<r)(h1:1≤h)(gp:0<g)(cut:bandStart g≤τ)
    (x0:0≤x)(xh:x≤h)(norm:m*r^2=1)(scale:r*h*τ=1):
    let a:=max 1 x
    0<a ∧ a≤h ∧ a≤m ∧ x^2≤g*m/4:=by
  intro a
  have τ1:1≤τ:=(le_max_left ..).trans cut
  have a1:1≤a:=le_max_left ..
  have h0:0≤h:=by linarith
  have ah:a≤h:=max_le h1 xh
  have hh:(h*τ)^2=m:=by
    apply (mul_left_cancel₀ (sq_pos_of_pos rp).ne')
    calc r^2*(h*τ)^2=(r*h*τ)^2:=by ring
         _=1:=by rw [scale];norm_num
         _=r^2*m:=by linarith only [norm,mul_comm m (r^2)]
  have h2:h^2≤m:=by rw [←hh];exact pow_le_pow_left₀ h0 (le_mul_of_one_le_right h0 τ1) 2
  have τs:sqrt (8/g)≤τ:=(le_max_right ..).trans cut
  have sq:=pow_le_pow_left₀ (sqrt_nonneg _) τs 2
  rw [sq_sqrt (by positivity)] at sq
  have gt:= (div_le_iff₀ gp).1 sq
  have hs:=mul_le_mul_of_nonneg_left gt (sq_nonneg h)
  rw [mul_pow] at hh
  have x2:=pow_le_pow_left₀ x0 xh 2
  refine ⟨by linarith,ah,by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)],?_⟩
  calc _≤h^2:=x2
       _≤g*(h^2*τ^2)/4:=by nlinarith only [hs,sq_nonneg h]
       _=g*m/4:=by rw [hh]

theorem bandFloor {m x a g F C:ℝ}(m1:1≤m)(gp:0<g)(am:a≤m)(x2:x^2≤g*m/4)
    (floor:1/m≤F)(mills:exp (a^2/2-a*x)≤C*a*gaussianTail x)(C0:0≤C):
    exp (-(g*m)/4)≤ (C*(2/(g/8)^2))*gaussianTail x*F:=by
  have expL:exp (-(g*m)/4)≤exp (a^2/2-a*x)*exp (-(m*(g/8))):=by
    rw [←exp_add,exp_le_exp];nlinarith [sq_nonneg (a-x)]
  have H:=floor_budget (by linarith : 0<m) (by linarith : 0<g/8) am floor
  have Q0:0≤gaussianTail x:=ENNReal.toReal_nonneg
  calc _≤_:=expL
       _≤(C*a*gaussianTail x)*exp (-(m*(g/8))):=mul_le_mul_of_nonneg_right mills (exp_pos _).le
       _=(C*gaussianTail x)*(a*exp (-(m*(g/8)))):=by ring
       _≤_:=((mul_le_mul_of_nonneg_left H (mul_nonneg C0 Q0))).trans_eq (by ring)

theorem bandFactors {m a g:ℝ}(m1:1≤m)(a0:0≤a)(am:a≤m)(gp:0<g):
    let σ:=bandwidth g m
    let δ:=bandShift g m
    let U:=2/(g/2)^2
    σ^2*a^2/2+a*δ≤U^2/2+U ∧ σ^2/δ^2≤exp (-(g*m)/4) ∧
    sqrt (min 1 (2*(sqrt (2*π))⁻¹*(2*δ))) ≤sqrt (4*(sqrt (2*π))⁻¹)*exp (-(g*m)/4):=by
  intro σ δ U
  have mp:0<m:=by linarith
  have qp:0≤g*m:=mul_nonneg gp.le mp.le
  have du:a*δ≤U:=by
    have h:=floor_budget mp (by linarith : 0<g/2) am (show 1/m≤1 by simpa only [div_le_one mp] using m1)
    convert h using 1 <;> dsimp [δ,U,bandShift] <;> ring_nf
  have sd:σ≤δ:=exp_le_exp.mpr (by nlinarith : -(g*m)≤ -(g*m)/2)
  have sa:0≤σ*a:=mul_nonneg (exp_pos _).le a0
  have su:σ*a≤U:=(mul_le_mul_of_nonneg_right sd a0).trans (by simpa [mul_comm] using du)
  have R:σ^2/δ^2=exp (-(g*m)):=by
    dsimp [σ,δ,bandwidth,bandShift];rw [←exp_nat_mul,←exp_nat_mul,←exp_sub];congr 1;push_cast;ring
  have D:sqrt δ=exp (-(g*m)/4):=by
    dsimp only [δ,bandShift];rw [←exp_half];congr 1;ring
  constructor
  · have h:=pow_le_pow_left₀ sa su 2;rw [mul_pow] at h;linarith only [h,du]
  · constructor
    · rw [R,exp_le_exp];linarith only [qp]
    · apply (sqrt_le_sqrt (min_le_right _ _)).trans_eq
      rw [show 2*(sqrt (2*π))⁻¹*(2*δ)=4*(sqrt (2*π))⁻¹*δ by ring,sqrt_mul (by positivity),D]

theorem bandMagnitude {β h x:ℝ}(h1:1≤h)(x0:0≤x)(xh:x≤h)(sk:|β| *h^3≤1):
    sqrt (3*(1+β^2/6+β^2*x^2/2))≤3:=by
  have h0:0≤h:=by linarith
  have h3:1≤h^3:=one_le_pow₀ h1
  have bh:|β| *h≤1:=(mul_le_mul_of_nonneg_left (by nlinarith [pow_le_pow_right₀ h1 (by decide : 1≤3)] : h≤h^3) (abs_nonneg _)).trans sk
  have b:|β|≤1:=(le_mul_of_one_le_right (abs_nonneg _) h3).trans sk
  have bx:|β| *x≤1:=(mul_le_mul_of_nonneg_left xh (abs_nonneg _)).trans bh
  have s1:=pow_le_pow_left₀ (abs_nonneg β) b 2
  have s2:=pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) x0) bx 2
  rw [mul_pow,sq_abs] at s2
  rw [sq_abs] at s1
  apply (sqrt_le_iff ..).2;constructor <;> nlinarith

end SelfNormalized.ScalarTangent
