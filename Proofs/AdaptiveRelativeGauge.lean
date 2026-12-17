import AdaptiveGauges
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open Deletion
set_option maxHeartbeats 500000
theorem relative_gauge {K C g:ℝ} (Kp:0<K) (Cp:0<C) (gp:0<g):
    ∃ B:ℝ,0<B ∧ ∀ {q m r h τ x γ:ℝ},q≤4 → 1≤m → 1≤τ → 0≤x → max 1 x≤h → 0<r →
    r*h*τ=1 → m*r^2=1 →
    let a:=max 1 x
    let F:=m*τ^(-q)
    let G:=(m*γ/τ^3)^2
    let E:=4*(2*exp 1*(m*(K*τ^(-q)))+(m*(4*|γ|/τ^3))^2)
    2*exp (a^2/2-a*x)*C*(2*x*(4*E/(h^2)^2)+exp (-(m*g))*(2*(3+2*exp 1)))≤
       B*gaussianTail x*(F+G):=by
  obtain ⟨J,Jp,js⟩:=mills_all
  let A:=8*exp 1*K+64
  let D:=2*(3+2*exp 1)
  let B:=2*J*C*(8*A+(2/g^2)*D)
  have Ap:0<A:=by dsimp [A];positivity
  have Dp:0<D:=by dsimp [D];positivity
  refine ⟨B,by dsimp [B];positivity,?_⟩
  intro q m r h τ x γ q4 m1 t1 xn hbig rp size norm a F G E
  have a1:1≤a:=le_max_left ..;have ah:a≤h:=hbig
  have an:0≤a:=by linarith
  have xh:x≤h:=(le_max_right ..).trans hbig
  have h1:1≤h:=a1.trans ah;have hp:0<h:=by linarith
  have mp:0<m:=by linarith
  obtain ⟨f0,hm⟩:=cutoff_floor q4 m1 t1 h1 rp size norm
  have fn:0≤F:=by dsimp [F];positivity
  have gn:0≤G:=sq_nonneg _
  have FF:F≤F+G:=by linarith
  have GG:G≤F+G:=by linarith
  have En:0≤E:=by dsimp [E];positivity
  have EU:E≤A*(F+G):=by
    have ca:(m*(4*|γ|/τ^3))^2=16*G:=by dsimp [G];rw [mul_pow,div_pow,mul_pow,sq_abs];ring
    dsimp only [E];rw [ca]
    change _≤(8*exp 1*K+64)*(F+G)
    have e1:=mul_le_mul_of_nonneg_left FF (by positivity :0≤8*exp 1*K)
    have e2:=mul_le_mul_of_nonneg_left GG (by norm_num : (0:ℝ)≤64)
    change m*τ^(-q)≤F+G at FF
    calc 4*(2*exp 1*(m*(K*τ^(-q)))+16*G)=(8*exp 1*K)*F+64*G:=by dsimp only [F];ring
         _ ≤ _ :=(add_le_add e1 e2).trans_eq (by ring)
  have ax:a*x≤(h^2)^2:=by
    have a2:a*x≤h^2:=by rw [pow_two];exact mul_le_mul ah xh xn hp.le
    have s:1≤h^2:=one_le_pow₀ h1
    exact a2.trans (by rw [pow_two (h^2)];exact le_mul_of_one_le_right (sq_nonneg _) s)
  have main:a*(2*x*(4*E/(h^2)^2))≤8*A*(F+G):=by
    calc a*(2*x*(4*E/(h^2)^2))=8*E*(a*x/(h^2)^2):=by ring
         _ ≤ 8*E*1:=mul_le_mul_of_nonneg_left ((div_le_one (by positivity : 0<(h^2)^2)).mpr ax) (by positivity)
         _ ≤ _ :=by rw [mul_one];calc 8*E≤8*(A*(F+G)):=by gcongr
                                      _ = _ :=by ring
  have small:=floor_budget (a:=a) mp gp (ah.trans hm) (f0.trans FF)
  have bracket:a*(2*x*(4*E/(h^2)^2)+exp (-(m*g))*D)≤(8*A+(2/g^2)*D)*(F+G):=by
    have u:=mul_le_mul_of_nonneg_right small Dp.le
    calc a*(2*x*(4*E/(h^2)^2)+exp (-(m*g))*D)=a*(2*x*(4*E/(h^2)^2))+(a*exp (-(m*g)))*D:=by ring
         _ ≤ _ :=(add_le_add main u).trans_eq (by ring)
  have Qn:0≤gaussianTail x:=ENNReal.toReal_nonneg
  have r2:=mul_le_mul_of_nonneg_left bracket (show 0≤2*J*C*gaussianTail x by positivity)
  have M:=js x xn
  change exp (a^2/2-a*x)≤J*a*gaussianTail x at M
  let Z:=2*x*(4*E/(h^2)^2)+exp (-(m*g))*D
  have zn:0≤Z:=by dsimp [Z];positivity
  change 2*exp (a^2/2-a*x)*C*Z≤_
  calc 2*exp (a^2/2-a*x)*C*Z≤2*(J*a*gaussianTail x)*C*Z:=by gcongr
       _ = (2*J*C*gaussianTail x)*(a*Z):=by ring
       _ ≤ _ :=r2.trans_eq (by dsimp only [B];ring)
end SelfNormalized.AdaptiveMarks
end
