import SupCoordinateTests
open Real
noncomputable section
namespace SelfNormalized.OrdinaryCLT
theorem hybrid_scale {h β:ℝ}(hp:0<h)(bp:0<β)(G n:ℕ)(hn:1≤n)(scale:(n:ℝ)*h^2=1):
    h≤1 ∧ (((1/2:ℝ)≤((n-1:ℕ):ℝ)*h^2 ∧ ((n-1:ℕ):ℝ)*h^2≤1 ∧ (G:ℝ)≤β*((n-1:ℕ):ℝ)/8 ∧
      exp (-β*((n-1:ℕ):ℝ)/8)≤(512/β^2)*h^3) ∨ 1≤(2+8*G/β)^2*h^3):=by
  have nn:(1:ℝ)≤n:=by exact_mod_cast hn
  have h1:h≤1:=by
    have s:h^2≤1:=by nlinarith only [scale,mul_le_mul_of_nonneg_right nn (sq_nonneg h)]
    nlinarith only [s,hp,sq_nonneg (h-1)]
  have cast:((n-1:ℕ):ℝ)=(n:ℝ)-1:=by rw [Nat.cast_sub hn];norm_num
  have hlo1:h^4≤h^3:=by simpa only [pow_succ,mul_one] using mul_le_mul_of_nonneg_left h1 (pow_nonneg hp.le 3)
  have id:(n:ℝ)^2*h^4=1:=by calc
    _=((n:ℝ)*h^2)^2:=by ring
    _=1:=by rw [scale];norm_num
  refine ⟨h1,?_⟩
  rw [cast]
  by_cases big:(2+8*(G:ℝ)/β)≤n
  · left
    have g0:0≤8*(G:ℝ)/β:=by positivity
    have n2:(2:ℝ)≤n:=by linarith
    have half:(n:ℝ)/2≤(n:ℝ)-1:=by linarith
    have nm:0<(n:ℝ)-1:=by linarith
    have x:=Real.pow_div_factorial_le_exp _ (show 0≤β*((n:ℝ)-1)/8 by positivity) 2
    norm_num only [Nat.factorial, Nat.cast_ofNat, Nat.cast_one,Nat.cast_mul] at x
    have q:0<β*((n:ℝ)-1)/8:=by positivity
    refine ⟨?_,?_,?_,?_⟩
    · nlinarith only [scale,mul_le_mul_of_nonneg_right half (sq_nonneg h)]
    · nlinarith only [scale,sq_nonneg h]
    · have le:(8*(G:ℝ))/β≤(n:ℝ)-1:=by linarith;
      have w:=(div_le_iff₀ bp).mp le;linarith
    · rw [show -β*((n:ℝ)-1)/8= -(β*((n:ℝ)-1)/8) by ring,Real.exp_neg]
      have ub:=one_div_le_one_div_of_le (by positivity:0<(β*((n:ℝ)-1)/8)^2 / 2) (show (β*((n:ℝ)-1)/8)^2/2≤exp _ from by norm_num at x ⊢;exact x)
      simp only [one_div] at ub
      apply ub.trans
      have L:=pow_le_pow_left₀ (by positivity:0≤(n:ℝ)/2) half 2
      calc
        _ = (128/β^2)*(1/((n:ℝ)-1)^2):=by field_simp;ring
        _ ≤ (128/β^2)*(4*h^4):=by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          apply (div_le_iff₀ (sq_pos_of_pos nm)).2
          nlinarith only [id,mul_le_mul_of_nonneg_right L (pow_nonneg hp.le 4)]
        _ = (512/β^2)*h^4:=by ring
        _ ≤ _:=mul_le_mul_of_nonneg_left hlo1 (by positivity)
  · right
    have bound:(n:ℝ)≤2+8*G/β:=(lt_of_not_ge big).le
    have bound2:=pow_le_pow_left₀ (by positivity:0≤(n:ℝ)) bound 2
    calc 1=(n:ℝ)^2*h^4:=id.symm
         _≤(2+8*G/β)^2*h^4:=mul_le_mul_of_nonneg_right bound2 (by positivity)
         _≤_:=mul_le_mul_of_nonneg_left hlo1 (sq_nonneg _)
end SelfNormalized.OrdinaryCLT
