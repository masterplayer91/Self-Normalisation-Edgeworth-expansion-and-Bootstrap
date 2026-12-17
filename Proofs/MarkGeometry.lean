import PopulationDeletion
open Set Real Filter
noncomputable section
namespace SelfNormalized.PhysicalTail
open Deletion FaceDeletion

def MillsConstant := max (2*sqrt (2*π)) (exp (1/2)*centralFactor)
theorem all_mills {t:ℝ} (t0:0≤t):
    let a:=max 1 t
    exp (a^2/2-a*t)/a≤MillsConstant*gaussianTail t := by
  intro a
  have g:0≤gaussianTail t:=ENNReal.toReal_nonneg
  by_cases t1:1≤t
  · dsimp only [a];rw [max_eq_right t1,show t^2/2-t*t= -t^2/2 by ring]
    exact (mills_eval t1).trans (mul_le_mul_of_nonneg_right (le_max_left ..) g)
  · dsimp only [a];rw [max_eq_left (le_of_not_ge t1),one_pow,one_mul,div_one]
    have lo:=gaussian_mass_budget (t:=t) (k:=2) (by nlinarith)
    norm_num only [show (2:ℝ)*2=4 by norm_num] at lo
    have s : 0<(sqrt (2*π))⁻¹*exp (-1) := by positivity
    have cen:1≤centralFactor*gaussianTail t := by unfold centralFactor;rw [div_mul_eq_mul_div,le_div_iff₀ s];linarith
    have p:=mul_le_mul_of_nonneg_left cen (exp_pos (1/2)).le
    exact (exp_le_exp.mpr (sub_le_self _ t0)).trans (by simpa only [mul_one,mul_assoc] using p.trans (by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) g))

/-- At the actual full divisor all three real source bounds allow marks of size
Λ=L D^(5/2), uniformly even when t³/√n diverges. -/
theorem mark_geometry {n L D H t:ℝ} (np:1≤n) (L1:1≤L) (D1:1≤D)
    (H0:0≤H) (dom:4*(H+1)^2≤D) (t0:0≤t) (tr:t≤H*sqrt (L+D)) :
    let h:=(sqrt n)⁻¹
    let X:=sqrt L/sqrt n
    let τ:=(D*X)⁻¹
    let a:=max 1 t
    let Λ:=L*D^(5/2:ℝ)
    D*X≤1 →
    0<a ∧ a≤n ∧ 2*(a*t)≤Λ ∧ τ*h*|a|≤1 ∧ τ*h*|t|≤1 ∧
    |h*a|≤4*D^(3/2:ℝ)*X ∧
    ∀u∈({0,Λ,-Λ}:Set ℝ),|-(h^2)*a*t/2+u*h^2|≤4*D^(5/2:ℝ)*X^2 := by
  intro h X τ a Λ dx
  have np':0<n:=by linarith
  have Lp:0<L:=by linarith
  have Dp:0<D:=by linarith
  have xp:0<X:=div_pos (sqrt_pos.mpr Lp) (sqrt_pos.mpr np')
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np')
  have sp:1≤sqrt (L+D):=one_le_sqrt.mpr (by linarith)
  have ap:0<a:=zero_lt_one.trans_le (le_max_left ..)
  have ta:t≤a:=le_max_right ..
  have ha:a≤(H+1)*sqrt (L+D):=max_le (by nlinarith) (by linarith)
  have geo:=scalar_geometry np' np' (by linarith) L1 D1 (by linarith : 0≤H+1) dom ap.le ha
  have haα:τ*h*|a|≤1:=geo.1
  have taα:τ*h*|t|≤1:=(mul_le_mul_of_nonneg_left (show |t|≤|a| by rwa [abs_of_nonneg t0,abs_of_pos ap])
    (by dsimp only [τ];positivity : 0≤τ*h)).trans haα
  have hat:h*a≤D*X:=by rw [abs_of_pos ap,mul_assoc,←div_eq_inv_mul,div_le_one (mul_pos Dp xp)] at haα;exact haα
  have an:a≤n := by
    have A:=hat.trans dx;dsimp only [h] at A;rw [←div_eq_inv_mul,div_le_one (sqrt_pos.mpr np')] at A
    apply A.trans;apply (sqrt_le_iff).mpr;refine ⟨np'.le,?_⟩;nlinarith [mul_nonneg np'.le (show 0≤n-1 by linarith)]
  have d25 : D^2≤D^(5/2:ℝ):=by convert rpow_le_rpow_of_exponent_le D1 (by norm_num : (2:ℝ)≤5/2) using 1;norm_cast
  have Ll:0≤Λ:=mul_nonneg Lp.le (rpow_nonneg Dp.le _)
  have ac : 2*(a*t)≤Λ := by
    have s2:=pow_le_pow_left₀ ap.le ha 2;rw [mul_pow,sq_sqrt (by linarith)] at s2
    have Ld:L+D≤2*L*D:=by nlinarith [mul_nonneg (show 0≤L-1 by linarith) (show 0≤D-1 by linarith)]
    have a2:=s2.trans (mul_le_mul_of_nonneg_left Ld (sq_nonneg (H+1)))
    have dom' := mul_le_mul_of_nonneg_right dom (mul_nonneg Lp.le Dp.le)
    have toc:=mul_le_mul_of_nonneg_left ta ap.le
    have f:=mul_le_mul_of_nonneg_left d25 Lp.le
    dsimp only [Λ];nlinarith only [toc,a2,dom',f]
  refine ⟨ap,an,ac,haα,taα,?_,?_⟩
  · apply geo.2.1.trans;nlinarith [mul_nonneg (rpow_nonneg Dp.le (3/2:ℝ)) xp.le]
  intro u hu
  have au : |u|≤Λ:=by rcases hu with hu|hu|hu <;> change u=_ at hu <;> subst u <;> simp [abs_of_nonneg Ll,Ll]
  have id : Λ*h^2=D^(5/2:ℝ)*X^2 := by
    dsimp only [Λ,h,X];rw [inv_pow,sq_sqrt np'.le,div_pow,sq_sqrt Lp.le,sq_sqrt np'.le];ring
  have term := mul_le_mul_of_nonneg_right au (sq_nonneg h)
  have tgt := mul_le_mul_of_nonneg_right ac (sq_nonneg h)
  apply (abs_add_le ..).trans
  rw [abs_div,abs_mul,abs_mul,abs_neg,abs_of_nonneg (sq_nonneg h),abs_of_nonneg t0,abs_of_pos ap,
    abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_nonneg (sq_nonneg h)]
  nlinarith only [term,tgt,id,mul_nonneg Ll (sq_nonneg h)]
end SelfNormalized.PhysicalTail
end
