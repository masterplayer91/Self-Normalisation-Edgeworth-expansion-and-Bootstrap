import SelfNormalized.Section827PopMix
import SelfNormalized.Section827TaylorPhase
import SelfNormalized.Section827PopScalar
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
open Scaled

def mixExp (s t:ℝ):ℂ:=-(s:ℂ)^2/2+t*I
theorem exp_mix (s t:ℝ):Complex.exp (mixExp s t)=mixArm s t:=by
  rw [mixExp,Complex.exp_add,mixArm,rowNormal,Complex.ofReal_exp]
  push_cast <;> rfl

theorem mixExponent (hs:|s|≤u) (ht:|t|≤u^2):‖mixExp s t‖≤2*u^2:=by
  have a:=pow_le_pow_left₀ (abs_nonneg _) hs 2
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,Complex.norm_I,mul_one,norm_div,norm_neg,norm_pow,Complex.norm_ofNat,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith [sq_nonneg u]

theorem mixArm_cost (hs:|s|≤u) (ht:|t|≤u^2):‖1-mixArm s t‖≤16*u^2:=by
  have h:‖Complex.exp (mixExp s t)‖≤1:=by rw [exp_mix];exact mixArm_le ..
  have t:=rem1 (mixExponent hs ht) h
  rw [exp_mix,norm_sub_rev] at t
  exact t.trans_eq (by ring)

theorem mix_even_symbol (s t:ℝ):evenSymbol 1 s t= -(s:ℂ)^4/12:=by
  unfold evenSymbol;push_cast;ring
theorem mix_even_price (hs:|s|≤u) (t:ℝ):‖evenSymbol 1 s t‖≤u^4:=by
  rw [mix_even_symbol,norm_div,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat]
  linarith [pow_le_pow_left₀ (abs_nonneg _) hs 4,pow_nonneg ((abs_nonneg _).trans hs) 4]

theorem mix_left (hs:|s|≤u) (ht:|t|≤u^2):‖mixDelta s t‖≤80*u^3:=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have w:=wave_price hs ht
  have r:=ref_price un (sq_nonneg s) (by simpa using pow_le_pow_left₀ (abs_nonneg _) hs 2) ht
  rw [show Complex.exp (↑(-s^2/2:ℝ)+↑t*I)=mixArm s t by
    rw [←exp_mix];unfold mixExp;push_cast <;> rfl] at r
  rw [show mixDelta s t=(Complex.exp (↑(s+t)*I) -
      (↑(1-s^2/2:ℝ) + ↑(s+t)*I))-(mixArm s t-(↑(1-s^2/2:ℝ)+↑t*I)) by
    unfold mixDelta;push_cast;ring]
  exact (norm_sub_le ..).trans ((add_le_add w r).trans_eq (by ring))

#print axioms mix_left

open Complex (I)
open Scaled

theorem mix_taylor (hs:|s|≤u) (ht:|t|≤u^2):
    ‖(mixDelta s t-mixDelta (-s) t)/2 - oddSymbol s t‖≤24*u^5 ∧
    ‖(mixDelta s t+mixDelta (-s) t)/2 - evenSymbol 1 s t‖≤96*u^6:=by
  let x:ℂ:=↑s*I
  let y:ℂ:=↑t*I
  have hx:‖x‖≤u:=by simpa [x,norm_mul] using hs
  have hy:‖y‖≤u^2:=by simpa [y,norm_mul] using ht
  have he:‖Complex.exp x‖≤1:=(Complex.norm_exp_ofReal_mul_I _).le
  have hn:‖Complex.exp (-x)‖≤1:=by
    unfold x;rw [←neg_mul,←Complex.ofReal_neg,Complex.norm_exp_ofReal_mul_I]
  have hg:‖Complex.exp y‖≤1:=(Complex.norm_exp_ofReal_mul_I _).le
  have h:‖Complex.exp (mixExp s t)‖≤1:=by rw [exp_mix];exact mixArm_le ..
  have j:=rem3 (mixExponent hs ht) h
  rw [exp_mix] at j
  have ep:mixDelta s t=Complex.exp (x+y)-mixArm s t-x:=by
    unfold mixDelta x y; rw [Complex.ofReal_add,add_mul]
  have en:mixDelta (-s) t=Complex.exp (-x+y)-mixArm s t-(-x):=by
    simp [mixDelta,x,y,Complex.ofReal_add,add_mul,mixArm,rowNormal]
  have eq:x^2= -(s:ℂ)^2:=by simp [x,mul_pow,Complex.I_sq]
  rw [ep,en]
  constructor
  · have k:oddSymbol s t=x^3/6+x*y:=by
      rw [pow_succ,eq]
      unfold oddSymbol x y;linear_combination (-(s:ℂ)*t)*Complex.I_sq
    rw [k]
    convert odd_phase hx he hn hy hg using 2
    ring
  rw [mix_even_symbol]
  have B:=(norm_sub_le ..).trans (add_le_add (even_phase hx he hn hy hg) j)
  refine le_trans (le_of_eq ?_) (B.trans_eq (by ring))
  congr 1
  rw [show x^4=(x^2)^2 by ring,eq]
  unfold mixExp y;ring

#print axioms mix_taylor
end SelfNormalized.TwoRunBounds.Pop
end
