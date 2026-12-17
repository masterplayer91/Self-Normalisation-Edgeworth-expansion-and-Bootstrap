import AdaptiveWindow
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.AdaptiveMarks
open FaceDeletion Deletion PhysicalTail
set_option maxHeartbeats 500000
/-- Mills conversion with the positive near-zero tilt a=max(1,x). -/
theorem mills_all: ∃C:ℝ,0<C ∧ ∀x:ℝ,0≤x →
    let a:=max 1 x
    exp (a^2/2-a*x)≤C*a*gaussianTail x:=by
  let S:=2*sqrt (2*π)
  let B:=exp (1/2)*centralFactor
  have Sp:0<S:=by dsimp [S];positivity
  have Bp:0<B:=by dsimp [B,centralFactor];positivity
  refine ⟨max S B,Sp.trans_le (le_max_left ..),?_⟩
  intro x xn a
  have Qn:0≤gaussianTail x:=ENNReal.toReal_nonneg
  rcases le_total 1 x with large|near
  · have xp:0<x:=by linarith
    have eq:a=x:=max_eq_right large
    rw [eq,show x^2/2-x*x= -(x^2)/2 by ring]
    have m:exp (-(x^2)/2)≤S*gaussianTail x*x:=(div_le_iff₀ xp).mp (mills_eval large)
    have b:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left S B) Qn) xn
    exact m.trans (b.trans_eq (by ring))
  · have eq:a=1:=max_eq_left near
    rw [eq,one_pow,one_mul,mul_one]
    have z:=gaussian_mass_budget (t:=x) (k:=2) (by nlinarith [sq_nonneg (1-x),mul_le_mul_of_nonneg_left near xn])
    norm_num only [show (2:ℝ)*2=4 by norm_num] at z
    have c:0<(sqrt (2*π))⁻¹*exp (-1):=by positivity
    have cent:1≤centralFactor*gaussianTail x:=by unfold centralFactor;rw [div_mul_eq_mul_div,le_div_iff₀ c];linarith
    have u:=mul_le_mul_of_nonneg_left cent (exp_pos (1/2)).le
    have v:=mul_le_mul_of_nonneg_right (le_max_right S B) Qn
    exact (exp_le_exp.mpr (sub_le_self _ xn)).trans ((by simpa only [mul_one,mul_assoc,B] using u : exp (1/2)≤B*gaussianTail x).trans v)

/-- Exponentially small window errors are dominated by the unavoidable fractional-moment
budget, also at an adaptive tilt as large as sqrt(m). -/
theorem floor_budget {m g a F:ℝ} (mp:0<m) (gp:0<g) (am:a≤m) (floor:1/m≤F):
    a*exp (-(m*g))≤(2/g^2)*F:=by
  have hb:=Real.pow_div_factorial_le_exp (m*g) (mul_nonneg mp.le gp.le) 2
  norm_num at hb
  have ex: m*exp (-(m*g))≤(2/g^2)*(1/m):=by
    rw [exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    apply (mul_le_mul_iff_of_pos_right (show 0<g^2*m by positivity)).mp
    have eq:(2/g^2*(1/m)*exp (m*g))*(g^2*m)=2*exp (m*g):=by field_simp
    rw [eq];nlinarith only [hb]
  exact (mul_le_mul_of_nonneg_right am (exp_pos _).le).trans (ex.trans (mul_le_mul_of_nonneg_left floor (by positivity)))

theorem cutoff_floor {q m r h τ:ℝ} (q4:q≤4) (m1:1≤m) (t1:1≤τ) (h1:1≤h) (rp:0<r)
    (scale:r*h*τ=1) (norm:m*r^2=1): 1/m≤m*τ^(-q) ∧ h≤m:=by
  have mp:0<m:=by linarith
  have tp:0<τ:=by linarith
  have hp:0<h:=by linarith
  have hte:(h*τ)^2=m:=by
    apply (mul_left_cancel₀ (sq_pos_of_pos rp).ne')
    calc r^2*(h*τ)^2=(r*h*τ)^2:=by ring
         _ = 1 := by rw [scale];norm_num
         _ = r^2*m := by linarith only [norm,mul_comm m (r^2)]
  have hl:h≤h*τ:=le_mul_of_one_le_right hp.le t1
  have tl:τ≤h*τ:=le_mul_of_one_le_left tp.le h1
  have h2: h^2≤m:=hte ▸ pow_le_pow_left₀ hp.le hl 2
  have t2: τ^2≤m:=hte ▸ pow_le_pow_left₀ tp.le tl 2
  have t4:τ^4≤m^2:=by rw [show τ^4=(τ^2)^2 by ring];exact pow_le_pow_left₀ (sq_nonneg _) t2 _
  have tk:τ^q≤τ^4:=by rw [←rpow_natCast τ 4];apply rpow_le_rpow_of_exponent_le t1;norm_num;exact q4
  rw [rpow_neg tp.le,←div_eq_mul_inv,div_le_div_iff₀ mp (rpow_pos_of_pos tp _)]
  exact ⟨by nlinarith only [tk,t4],(le_mul_of_one_le_right hp.le h1).trans (by simpa [pow_two] using h2)⟩
end SelfNormalized.AdaptiveMarks
end
