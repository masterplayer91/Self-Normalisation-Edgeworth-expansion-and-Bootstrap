import SelfNormalized.Section827PopLayer
import SelfNormalized.Section827PopBase
import SelfNormalized.Section827PopPrice
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows)
set_option maxHeartbeats 1800000
variable {n p m d : ℕ} {b ρ c M a t u s U : ℝ} {P : RowLaw p}

theorem blend_norm {f g:ℂ} (hf:‖f‖≤M) (hg:‖g‖≤M) (ht:t∈Icc (0:ℝ) 1):
    ‖blend f g t‖≤M:=by
  rw [show blend f g t=(t:ℂ)*f+↑(1-t:ℝ)*g by unfold blend;push_cast;ring]
  refine (norm_add_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
  exact (add_le_add (mul_le_mul_of_nonneg_left hf ht.1)
    (mul_le_mul_of_nonneg_left hg (sub_nonneg.mpr ht.2))).trans_eq (by ring)

/-- Dropping up to four rows costs only a constant in the common envelope. -/
theorem omit_decay [NeZero n] {k:ℕ} (hk:k≤4) {E:ℝ} (en:0≤E) (ap:0<a)
    {f g:ℂ} (hf:‖f‖≤exp (-a*min 1 (E/n))) (hg:‖g‖≤exp (-a*min 1 (E/n)))
    (ht:t∈Icc (0:ℝ) 1):
    ‖blend f g t ^ (n-k)‖≤exp (4*a)*exp (-a*min (n:ℝ) E):=by
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have e:min 1 (E/n)=min (n:ℝ) E/n:=by
    rw [←min_div_div_right np.le,div_self np.ne']
  have ex:min (n:ℝ) E=(n:ℝ)*min 1 (E/n):=by rw [e,mul_div_cancel₀ _ np.ne']
  have dn:(n:ℝ)≤((n-k:ℕ):ℝ)+4:=by exact_mod_cast (show n≤n-k+4 by omega)
  have u:=mul_le_mul_of_nonneg_right dn (le_min zero_le_one (div_nonneg en np.le))
  have v:=mul_le_mul_of_nonneg_left (min_le_left (1:ℝ) (E/n)) (show 0≤(4:ℝ) by norm_num)
  rw [norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (blend_norm hf hg ht) _).trans ?_
  rw [←exp_nat_mul,←exp_add,ex,exp_le_exp]
  linarith [mul_le_mul_of_nonneg_left u ap.le,mul_le_mul_of_nonneg_left v ap.le]

#print axioms omit_decay
end SelfNormalized.TwoRunBounds.Pop
end
