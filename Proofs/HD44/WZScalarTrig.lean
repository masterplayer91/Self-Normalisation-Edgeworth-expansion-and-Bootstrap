import HD44.WZScalarDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}

namespace Scalar
variable {h F G : ℝ → ℂ}
local notation "L" => 𝓝[≠] (0:ℝ)


def remainder (z : ℂ) := Complex.exp z - (1+z+z^2/2+z^3/6+z^4/24+z^5/120)

theorem tail5 (a : ℂ) :
    Tendsto (fun t => remainder (H t*a)/(H t)^5) L (𝓝 0) := by
  have w := (H_zero.norm.mul_const (‖a‖^6)).mul ((H_zero.mul_const a).norm.rexp)
  simp only [norm_zero,zero_mul] at w
  apply squeeze_zero_norm _ w
  intro t
  rw [norm_div,norm_pow]
  refine (div_le_div_of_nonneg_right (Uniform.Cubic.Weighted.rem6 (H t*a))
    (by positivity : 0 ≤ ‖H t‖^5)).trans ?_
  by_cases z : H t = 0
  · simp [z]
  apply (div_le_iff₀ (by positivity)).2
  rw [norm_mul,mul_pow]
  exact le_of_eq (by ring)

theorem tail4 (a : ℂ) :
    Tendsto (fun t => remainder (H t*a)/(H t)^4) L (𝓝 0) := by
  have u := (tail5 a).mul H_zero
  rw [mul_zero] at u
  refine u.congr' ?_
  filter_upwards [H_ne] with t ht
  rw [show (H t)^5 = (H t)^4*H t from pow_succ _ 4,←div_div,div_mul_cancel₀ _ ht]

theorem cosh (a : ℂ) :
    E S (fun t => Complex.cosh (H t*a)) 1 (a^2/2) (a^4/24) := by
  have u := ((tail4 a).add (tail4 (-a))).div_const 2
  rw [add_zero,zero_div] at u
  refine u.congr' ?_
  filter_upwards with t
  unfold err remainder S H Complex.cosh
  rw [mul_neg]
  ring

theorem sinh (a : ℂ) :
    E S (fun t => Complex.sinh (H t*a)/H t) a (a^3/6) (a^5/120) := by
  have u := ((tail5 a).sub (tail5 (-a))).div_const 2
  rw [sub_self,zero_div] at u
  refine u.congr' ?_
  filter_upwards [H_ne] with t ht
  unfold err remainder Complex.sinh
  rw [mul_neg,show S t = (H t)^2 from rfl]
  rw [←sub_div,div_right_comm,show (H t)^5 = H t * ((H t)^2)^2 by ring,←div_div]
  congr 1
  apply (div_eq_iff ht).2
  rw [sub_mul,div_mul_cancel₀ _ ht]
  ring

end Scalar
end HD44.Six.Counts.SparseRank.Tiles
