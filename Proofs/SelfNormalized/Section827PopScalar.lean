import SelfNormalized.Section827PopWave
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

open Complex (I)

theorem wave_price (hs:|s|≤u) (ht:|t|≤u^2):
    ‖Complex.exp (↑(s+t)*I) - (↑(1-s^2/2:ℝ) + ↑(s+t)*I)‖≤40*u^3:=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have small:|s+t|≤u+u^2:=(abs_add_le ..).trans (add_le_add hs ht)
  rcases le_total u (1/2) with h|h
  · have l:|s+t|≤2*u:=small.trans (by nlinarith)
    let x:ℂ:=↑(1-(s+t)^2/2:ℝ)+↑(s+t)*I
    refine (norm_sub_le_norm_sub_add_norm_sub _ x _).trans ?_
    have r:=OrdinaryWildThreeHalves.Section811.cexp_I_taylor2 (l.trans (by linarith))
    have e:‖x-(↑(1-s^2/2:ℝ)+↑(s+t)*I)‖≤(3*u)*u^2/2:=by
      unfold x
      rw [add_sub_add_right_eq_sub,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
        show 1-(s+t)^2/2-(1-s^2/2)= -(s+(s+t))*t/2 by ring,abs_div,abs_mul,abs_neg,
        abs_of_pos (by norm_num:0<(2:ℝ))]
      have hp:|s+(s+t)|≤3*u:=(abs_add_le ..).trans (by linarith only [hs,l])
      exact div_le_div_of_nonneg_right (mul_le_mul hp ht (abs_nonneg _) (by positivity)) (by norm_num)
    exact (add_le_add r e).trans (by linarith only [pow_le_pow_left₀ (abs_nonneg _) l 3,show 0≤u^3 by positivity])
  refine (norm_sub_le ..).trans ((add_le_add le_rfl (norm_add_le ..)).trans ?_)
  rw [Complex.norm_exp_ofReal_mul_I,Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  have s2:=pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at s2
  have l:|1-s^2/2|≤1+u^2/2:=by rw [abs_le];constructor<;>nlinarith
  have hl: 1≤8*u^3:=by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)/2) h 3]
  nlinarith only [small,l,hl,mul_le_mul_of_nonneg_right h un,mul_le_mul_of_nonneg_right h (sq_nonneg u)]

theorem ref_price {v y:ℝ} (un:0≤u) (vn:0≤v) (ve:v≤u^2) (yq:|y|≤u^2):
    ‖Complex.exp (↑(-v/2:ℝ)+↑y*I)-(↑(1-v/2:ℝ)+↑y*I)‖ ≤40*u^3:=by
  let z:ℂ:=↑(-v/2:ℝ)+↑y*I
  have e:(↑(1-v/2:ℝ)+↑y*I:ℂ)=1+z:=by unfold z;push_cast;ring
  rw [e]
  have zz:‖z‖≤2*u^2:=by
    unfold z
    refine (norm_add_le ..).trans ?_
    rw [Complex.norm_real,Real.norm_eq_abs,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_nonpos (by linarith:-v/2≤0)]
    linarith
  rcases le_total u (1/2) with h|h
  · have l:‖z‖≤1:=zz.trans (by nlinarith)
    have r:=Complex.exp_bound l (n:=2) (by norm_num)
    norm_num [Finset.sum_range_succ] at r
    change ‖Complex.exp z - (1+z)‖≤_
    have u4:u^4≤u^3:=by rw [pow_succ];exact mul_le_of_le_one_right (by positivity) (by linarith)
    linarith only [r,pow_le_pow_left₀ (norm_nonneg _) zz 2,u4,show 0≤u^3 by positivity]
  refine (norm_sub_le ..).trans ((add_le_add le_rfl (norm_add_le ..)).trans ?_)
  rw [Complex.exp_add, norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,←Complex.ofReal_exp,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),norm_one]
  have hl:1≤8*u^3:=by nlinarith only [pow_le_pow_left₀ (by norm_num:0≤(1:ℝ)/2) h 3]
  nlinarith only [zz,hl,mul_le_mul_of_nonneg_right h (sq_nonneg u),
    exp_le_one_iff.mpr (by linarith:-v/2≤0)]

#print axioms ref_price
#print axioms wave_price
end SelfNormalized.TwoRunBounds.Pop
end
