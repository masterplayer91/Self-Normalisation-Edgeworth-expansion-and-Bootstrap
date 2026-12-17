import SelfNormalized.Section821Criterion
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.Specification (projectedGap)
open Section813 Motion
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def cost (c:ℝ) := exp 1 + 4 + exp c + tangentTaylorConstant c
theorem cost_big (c:ℝ) : 4 ≤ cost c ∧ exp 1+3 ≤ cost c ∧
    exp c + 2 ≤ cost c ∧ tangentTaylorConstant c ≤ cost c := by
  have t:0 ≤ tangentTaylorConstant c := by unfold tangentTaylorConstant;positivity
  unfold cost
  have e:=exp_pos 1
  have a:=exp_pos c
  refine ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem cost_nn (c:ℝ) : 0 ≤ cost c := le_trans (by norm_num) (cost_big c).1

/-- Common tilt, opposite linear parts, identical quadratic and score shifts. -/
theorem paired {z d:ℂ} {c:ℝ} (cap:(z-d).re≤c) (cap':(-z-d).re≤c) :
    ‖even (plus z d) (minus z d) - (1+core z d)‖ ≤ cost c * radius z d ^ 4 ∧
    ‖odd (plus z d) (minus z d) - z‖ ≤ cost c * radius z d ^ 3 := by
  have rn:=rnon z d
  obtain ⟨-,h1,h2,h3⟩:=cost_big c
  constructor
  · by_cases sm:radius z d ≤ 1
    · exact (small_avg sm).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
    have big:=le_of_not_ge sm
    have a:‖plus z d‖ ≤ exp c := by rw [plus,Complex.norm_exp];exact exp_le_exp.mpr cap
    have b:‖minus z d‖ ≤ exp c := by rw [minus,Complex.norm_exp];exact exp_le_exp.mpr cap'
    refine (norm_sub_le ..).trans ((add_le_add (even_le a b) (norm_add_le ..)).trans ?_)
    rw [norm_one]
    have h:0≤cost c:=cost_nn c
    linarith only [core_le z d, pow_le_pow_right₀ big (by decide:2≤4),
      one_le_pow₀ big (n:=4),mul_le_mul_of_nonneg_right h2 (pow_nonneg rn 4),
      le_mul_of_one_le_right (exp_nonneg c) (one_le_pow₀ big (n:=4))]
  · have a:=tangent_wave_remainder z d c cap
    have b:=tangent_wave_remainder (-z) d c cap'
    rw [norm_neg] at b
    rw [show odd (plus z d) (minus z d) - z =
      odd (Complex.exp (z-d)-(1+z+z^2/2-d))
        (Complex.exp (-z-d)-(1+(-z)+(-z)^2/2-d)) by unfold odd plus minus;ring]
    exact (odd_le a b).trans (mul_le_mul_of_nonneg_right h3 (by positivity))

/-- A kill has a constant price plus the local powers. The fourth
moment will be used only for the price of a deleted row. -/
theorem killed (z d:ℂ) (c:ℝ) :
    ‖even 0 0 - (1+core z d)‖ ≤ cost c * (radius z d ^ 4 + 1) ∧
    ‖odd 0 0 - z‖ ≤ cost c * (radius z d ^ 3 + 1) := by
  simp only [even,odd,zero_add,sub_zero,zero_div,zero_sub,norm_neg]
  have rn:=rnon z d
  have h:‖1+core z d‖≤1+radius z d^2:=by
    simpa only [norm_one] using (norm_add_le (1:ℂ) (core z d)).trans
      (add_le_add_left (core_le z d) _)
  have z1 : ‖z‖ ≤ radius z d := le_add_of_nonneg_right (sqrt_nonneg _)
  constructor
  · nlinarith only [h,sq_nonneg (radius z d^2 - 1),pow_nonneg rn 4,
      mul_le_mul_of_nonneg_right (cost_big c).1 (show 0≤radius z d^4+1 by positivity)]
  · have f:radius z d ≤ radius z d^3+1 := by
      rcases le_total (radius z d) 1 with a|a
      · linarith [pow_nonneg rn 3]
      · linarith [pow_le_pow_right₀ a (by decide:1≤3)]
    linarith only [z1,f,rn,mul_le_mul_of_nonneg_right (cost_big c).1
      (show 0≤radius z d^3+1 by positivity)]

end OrdinaryWildThreeHalves.EvenFit.Signed
