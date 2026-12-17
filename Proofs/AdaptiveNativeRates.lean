import AdaptiveRelative
open MeasureTheory ProbabilityTheory Real Filter Set
open scoped ENNReal BigOperators
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open Deletion
set_option maxHeartbeats 500000

theorem sixth_gaussian {x:ℝ} (xn:0≤x):
    (1+x)^6*gaussianTail x≤64*(1+SharpArbitraryMarks.gaussianAbsolute 6):=by
  let μ:=gaussianReal 0 1
  have qi:Integrable (fun y:ℝ=>|y|^ (6:ℕ)) μ:=by simpa only [rpow_natCast] using (SharpArbitraryMarks.gaussian_real_power (by norm_num : (0:ℝ)≤(6:ℕ)))
  have mo:=mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun y:ℝ=>pow_nonneg (abs_nonneg y) 6) qi (x^6)
  have sub:Ioi x⊆{y:ℝ|x^6≤|y|^6}:=fun y hy=>pow_le_pow_left₀ xn ((le_of_lt hy).trans (le_abs_self y)) _
  have p:=mul_le_mul_of_nonneg_left (measureReal_mono (μ:=μ) sub) (pow_nonneg xn 6)
  have ip:(∫y,|y|^(6:ℕ) ∂μ)=SharpArbitraryMarks.gaussianAbsolute 6:=by
    change (∫y:ℝ,|y|^(6:ℕ) ∂μ)=(∫y:ℝ,|y|^((6:ℕ):ℝ) ∂μ)
    simp only [rpow_natCast]
  have m:x^6*gaussianTail x≤SharpArbitraryMarks.gaussianAbsolute 6:=p.trans (mo.trans_eq ip)
  have G:0≤SharpArbitraryMarks.gaussianAbsolute 6:=by rw [←ip];exact integral_nonneg fun y=>pow_nonneg (abs_nonneg y) 6
  by_cases hx:1≤x
  · have h:1+x≤2*x:=by linarith
    have z:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith :0≤1+x) h 6) (show 0≤gaussianTail x from ENNReal.toReal_nonneg)
    rw [mul_pow] at z
    exact z.trans (by nlinarith only [m])
  · have h:1+x≤2:=by linarith
    have z:=mul_le_mul (pow_le_pow_left₀ (by linarith :0≤1+x) h 6) (measureReal_le_one (μ:=μ) (s:=Ioi x)) (show 0≤gaussianTail x from ENNReal.toReal_nonneg) (by norm_num :0≤(2:ℝ)^6)
    exact z.trans (by nlinarith only [G])

/-- Numerical native cutoff budgets and uniform comparison of the surviving skew
term with the fractional-moment rate after polynomial Gaussian damping. -/
theorem native_rates {N q M h γ:ℝ} (N1:1≤N) (hq:3≤q) (q4:q≤4) (M0:0≤M) (h1:1≤h)
    (hmax:h≤N^(1/64:ℝ)) (sk:|γ|≤1+M):
    let r:=(sqrt N)⁻¹
    let τ:=(r*h)⁻¹
    let β:=N^(1-q/2)
    N^(1/4:ℝ)≤τ ∧ r*h*τ=1 ∧ N*r^2=1 ∧
    N*τ^(-q)≤N^(-(1/4):ℝ) ∧ N*(4*|γ|/τ^3)≤4*(1+M)*N^(-(1/4):ℝ) ∧
    N*τ^(-q)+(N*γ/τ^3)^2 ≤ (1+(1+M)^2)*β*h^6 :=by
  intro r τ β
  have np:0<N:=by linarith
  have hp:0<h:=by linarith
  have rp:0<r:=inv_pos.mpr (sqrt_pos.mpr np)
  have scale:r*h*τ=1:=mul_inv_cancel₀ (mul_pos rp hp).ne'
  have nrm:N*r^2=1:=by dsimp [r];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have rr:r=N^(-(1/2):ℝ):=by dsimp [r];rw [sqrt_eq_rpow,rpow_neg np.le]
  have tN:N^(1/4:ℝ)≤τ:=by
    apply (le_inv_comm₀ (rpow_pos_of_pos np _) (mul_pos rp hp)).mpr
    rw [←rpow_neg np.le,rr]
    exact (mul_le_mul_of_nonneg_left hmax (rpow_nonneg np.le _)).trans (by rw [←rpow_add np];apply rpow_le_rpow_of_exponent_le N1;norm_num)
  have er:N*r^q=β:=by
    rw [rr,←rpow_mul np.le]
    calc N*N^(-(1/2)*q:ℝ)=N^(1:ℝ)*N^(-(1/2)*q:ℝ):=by rw [rpow_one]
         _ = N^(1-q/2):=by rw [←rpow_add np];congr 1;ring
  have F:N*τ^(-q)=β*h^q:=by
    change N*((r*h)⁻¹)^(-q)=β*h^q
    rw [rpow_neg (inv_pos.mpr (mul_pos rp hp)).le,inv_rpow (mul_pos rp hp).le,inv_inv,mul_rpow rp.le hp.le,←mul_assoc,er]
  have hq6:h^q≤h^(6:ℕ):=by rw [←rpow_natCast h 6];apply rpow_le_rpow_of_exponent_le h1;norm_num;linarith
  have b1:β≤N^(-(1/2):ℝ):=by apply rpow_le_rpow_of_exponent_le N1;linarith
  have h6:h^6≤N^((1/64:ℝ)*(6:ℕ)):=by rw [rpow_mul_natCast np.le];exact pow_le_pow_left₀ hp.le hmax _
  have Fd:N*τ^(-q)≤N^(-(1/4):ℝ):=by
    rw [F];apply (mul_le_mul b1 (hq6.trans h6) (rpow_nonneg hp.le _) (rpow_nonneg np.le _)).trans
    rw [←rpow_add np];apply rpow_le_rpow_of_exponent_le N1;norm_num
  have shift(c:ℝ):N*c/τ^3=(c*r)*h^3:=by
    dsimp only [τ];rw [inv_pow,div_inv_eq_mul,mul_pow]
    linear_combination (c*r*h^3)*nrm
  have S:N*(4*|γ|/τ^3)≤4*(1+M)*N^(-(1/4):ℝ):=by
    rw [←mul_div_assoc,shift]
    have h3:=pow_le_pow_left₀ hp.le hmax 3
    have k:r*h^3≤N^(-(1/4):ℝ):=by
      apply (mul_le_mul_of_nonneg_left h3 rp.le).trans
      rw [rr,←rpow_mul_natCast np.le,←rpow_add np];apply rpow_le_rpow_of_exponent_le N1;norm_num
    calc (4*|γ| *r)*h^3=(4*|γ|)*(r*h^3):=by ring
         _ ≤ _ :=mul_le_mul (mul_le_mul_of_nonneg_left sk (by norm_num : (0:ℝ)≤4)) k (by positivity) (by positivity)
  have rq:r^2≤β:=by rw [rr,←rpow_mul_natCast np.le];apply rpow_le_rpow_of_exponent_le N1;norm_num;linarith
  have skew2:γ^2≤(1+M)^2:=by rw [←sq_abs];exact pow_le_pow_left₀ (abs_nonneg _) sk _
  have posb:0≤β:=rpow_nonneg np.le _
  refine ⟨tN,scale,nrm,Fd,S,?_⟩
  rw [F,shift]
  calc β*h^q+(γ*r*h^3)^2=β*h^q+(γ^2*r^2)*h^6:=by ring
       _ ≤ β*h^6+((1+M)^2*β)*h^6:=add_le_add (mul_le_mul_of_nonneg_left hq6 posb)
         (mul_le_mul_of_nonneg_right (mul_le_mul skew2 rq (sq_nonneg _) (sq_nonneg _)) (pow_nonneg hp.le 6))
       _ = _ :=by ring
end SelfNormalized.AdaptiveMarks
end
