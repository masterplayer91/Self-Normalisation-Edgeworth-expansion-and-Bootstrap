import HD44.GradeRow
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open scoped Classical
namespace Weighted
variable {a b c d f z : ℂ} {r e : ℝ}


/-- Polynomial kept in the third-grade expansion. -/
def keep (a b c : ℂ) := 1+a+b+a^2/2+c+a*b+a^3/6
def keepCost := 81*exp 3+8

theorem taylor3 (z : ℂ) :
    ‖Complex.exp z - (1+z+z^2/2+z^3/6)‖ ≤ ‖z‖^4*exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 4
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h

theorem grade_identity (a b c : ℂ) :
    let w := a+b+c
    Complex.exp w-keep a b c =
      Complex.exp w-(1+w+w^2/2+w^3/6) +
      (2*a*c+(b+c)^2)/2 + (b+c)*(w^2+w*a+a^2)/6 := by
  dsimp only [keep];ring

theorem grade_three (rn : 0 ≤ r) (ru : r ≤ 1)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r^2) (hc : ‖c‖ ≤ r^3) :
    ‖Complex.exp (a+b+c)-keep a b c‖ ≤ keepCost*r^4 := by
  let w := a+b+c
  have bc : ‖b+c‖ ≤ 2*r^2 := by
    refine (norm_add_le ..).trans ?_
    linarith only [hb,hc,pow_le_pow_of_le_one rn ru (show 2 ≤ 3 by decide)]
  have val : ‖w‖ ≤ 3*r := by
    rw [show w = a+(b+c) by unfold w;ring]
    refine (norm_add_le ..).trans ?_
    linarith only [ha,bc,pow_le_of_le_one rn ru (show (2:ℕ) ≠ 0 by decide)]
  have sz : ‖w‖ ≤ 3 := by linarith
  have er := (taylor3 w).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) val 4) (exp_le_exp.mpr sz) (exp_pos _).le (by positivity))
  have q : ‖(2*a*c+(b+c)^2)/2‖ ≤ 3*r^4 := by
    rw [norm_div,Complex.norm_ofNat]
    refine (div_le_div_of_nonneg_right (norm_add_le ..) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_pow]
    linarith only [mul_le_mul ha hc (norm_nonneg _) rn,pow_le_pow_left₀ (norm_nonneg _) bc 2]
  have tri : ‖w^2+w*a+a^2‖ ≤ 13*r^2 := by
    refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
    rw [norm_pow,norm_mul,norm_pow]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) val 2,
      mul_le_mul val ha (norm_nonneg _) (by positivity),pow_le_pow_left₀ (norm_nonneg _) ha 2]
  have cub : ‖(b+c)*(w^2+w*a+a^2)/6‖ ≤ 5*r^4 := by
    rw [norm_div,norm_mul,Complex.norm_ofNat]
    linarith only [mul_le_mul bc tri (norm_nonneg _) (by positivity),pow_nonneg rn 4]
  rw [grade_identity]
  refine (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans (add_le_add er q)) cub).trans ?_)
  unfold keepCost
  exact le_of_eq (by ring)

end Weighted

end Cubic
end Uniform
end HD44.Six
