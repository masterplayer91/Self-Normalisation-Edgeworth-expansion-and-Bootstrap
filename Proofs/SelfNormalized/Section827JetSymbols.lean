import SelfNormalized.Section827TaylorBase
import SelfNormalized.Section827JetPair
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching liftGap momentBound)
set_option maxHeartbeats 1800000
variable {n p m k : ℕ} {ν : ProbabilityMeasure ℝ}
variable {r s t u a b K H M U C L ρ η κ : ℝ}

def rowNormal (s:ℝ):ℂ:=(Real.exp (-s^2/2):ℂ)
def jetConstant:ℝ:=(10:ℝ)^21
theorem jet_one:1≤jetConstant:=by norm_num [jetConstant]

theorem normal_norm (s:ℝ):‖rowNormal s‖ ≤ 1:=by
  rw [rowNormal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact exp_le_one_iff.mpr (by linarith [sq_nonneg s])

theorem normal_loss (hs:|s|≤u):‖1-rowNormal s‖ ≤ u^2:=by
  have e:=normal_norm s
  rw [rowNormal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)] at e
  rw [rowNormal,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr e)]
  have q:=pow_le_pow_left₀ (abs_nonneg _) hs 2
  rw [sq_abs] at q
  linarith [add_one_le_exp (-s^2/2),sq_nonneg s]

theorem odd_price (hs:|s|≤u) (ht:|t|≤u^2):‖oddSymbol s t‖≤2*u^3:=by
  have un:0≤u:=(abs_nonneg _).trans hs
  refine (norm_sub_le ..).trans ?_
  simp only [norm_mul,norm_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,one_mul,Complex.norm_ofNat]
  linarith only [mul_le_mul hs ht (abs_nonneg _) un, pow_le_pow_left₀ (abs_nonneg _) hs 3,
    pow_nonneg un 3]

theorem even_price (law:runPair ν r) (hs:|s|≤u) (ht:|t|≤u^2):
    ‖evenSymbol r s t‖≤12*u^4:=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have rn:‖(r:ℂ)-1‖≤4 ∧ ‖(r:ℂ)-3‖≤2:=by
    rw [←Complex.ofReal_one,←Complex.ofReal_ofNat,←Complex.ofReal_sub,←Complex.ofReal_sub,
        Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
    rcases law with ⟨_,rfl⟩|⟨_,rfl⟩ <;> norm_num [abs_le]
  unfold evenSymbol
  refine (norm_add_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  simp only [norm_mul,norm_neg,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_I,one_mul,Complex.norm_ofNat]
  have z:=pow_le_pow_left₀ (abs_nonneg _) hs 2
  have q:=mul_le_mul z ht (abs_nonneg _) (sq_nonneg u)
  rw [mul_assoc ‖(r:ℂ)-1‖ (|s|^2)]
  have first:=mul_le_mul rn.1 (pow_le_pow_left₀ (abs_nonneg _) ht 2) (sq_nonneg _) (by norm_num)
  have snd:=mul_le_mul rn.1 q (by positivity) (by norm_num)
  have third:=mul_le_mul rn.2 (pow_le_pow_left₀ (abs_nonneg _) hs 4) (by positivity) (by norm_num)
  linarith only [first,snd,third,pow_nonneg un 4]

theorem normal_replace {k:ℕ} {d:ℝ} {z y:ℂ}
    (hs:|s|≤u) (hd:d≤20) (p:‖y‖≤d*u^k)
    (h:‖z-y‖≤(10:ℝ)^20*u^(k+2)):
    ‖z-y*rowNormal s‖≤jetConstant*u^(k+2):=by
  have un:0≤u:=(abs_nonneg _).trans hs
  have bd:‖y‖≤20*u^k:=p.trans (mul_le_mul_of_nonneg_right hd (by positivity))
  rw [show z-y*rowNormal s=z-y+y*(1-rowNormal s) by ring]
  refine (norm_add_le ..).trans ((add_le_add h ?_).trans
    (show (10:ℝ)^20*u^(k+2)+20*u^k*u^2≤jetConstant*u^(k+2) by
      rw [pow_add];unfold jetConstant;linarith only [mul_nonneg (pow_nonneg un k) (sq_nonneg u)]))
  rw [norm_mul]
  exact mul_le_mul bd (normal_loss hs) (norm_nonneg _) (by positivity)

end SelfNormalized.TwoRunBounds
end
