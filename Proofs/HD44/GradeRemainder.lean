import HD44.GradeSymbols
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

theorem rem1 (z : ℂ) : ‖Complex.exp z - (1)‖ ≤ ‖z‖^1*exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 1
  norm_num [sum_range_succ,Nat.factorial] at h
  simpa only [pow_one] using h

theorem rem2 (z : ℂ) : ‖Complex.exp z - (1+z)‖ ≤ ‖z‖^2*exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 2
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h

theorem rem4 (z : ℂ) : ‖Complex.exp z - (1+z+z^2/2+z^3/6)‖ ≤ ‖z‖^4*exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 4
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h

theorem rem6 (z : ℂ) : ‖Complex.exp z - (1+z+z^2/2+z^3/6+z^4/24+z^5/120)‖ ≤ ‖z‖^6*exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 6
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h

/-- Expansion in powers of a and of the lumped perturbation b+c+d.
All residual products have total weighted degree at least six. -/
theorem weighted_split (a b c d : ℂ) :
    let z := b+c+d
    Complex.exp (a+b+c+d) - partial5 a b c d =
      (Complex.exp a - (1+a+a^2/2+a^3/6+a^4/24+a^5/120)) +
      Complex.exp a * (Complex.exp z - (1+z+z^2/2)) +
      (Complex.exp a - (1+a+a^2/2+a^3/6))*b +
      (Complex.exp a - (1+a+a^2/2))*c +
      (Complex.exp a - (1+a))*(d+b^2/2) +
      (Complex.exp a - 1)*(b*c) +
      Complex.exp a*(b*d+(c+d)^2/2) := by
  intro z
  rw [show a+b+c+d = a+z by unfold z;ring,Complex.exp_add]
  unfold partial5 p2 p3 p4 p5 z
  ring

theorem sum7 {u v w x y z q : ℂ} {a b c d e f g : ℝ}
    (h₁ : ‖u‖ ≤ a) (h₂ : ‖v‖ ≤ b) (h₃ : ‖w‖ ≤ c) (h₄ : ‖x‖ ≤ d)
    (h₅ : ‖y‖ ≤ e) (h₆ : ‖z‖ ≤ f) (h₇ : ‖q‖ ≤ g) :
    ‖u+v+w+x+y+z+q‖ ≤ a+b+c+d+e+f+g := by
  refine (norm_add_le ..).trans (add_le_add ?_ h₇)
  refine (norm_add_le ..).trans (add_le_add ?_ h₆)
  refine (norm_add_le ..).trans (add_le_add ?_ h₅)
  refine (norm_add_le ..).trans (add_le_add ?_ h₄)
  refine (norm_add_le ..).trans (add_le_add ?_ h₃)
  exact (norm_add_le ..).trans (add_le_add h₁ h₂)

theorem tail_factor {u v : ℂ} {k l : ℕ} (rn : 0 ≤ r) (ru : r ≤ 1)
    (ha : ‖a‖ ≤ r) (hu : ‖u‖ ≤ ‖a‖^k*exp ‖a‖) (hv : ‖v‖ ≤ e*r^l)
    (kl : k+l=6) : ‖u*v‖ ≤ e*(r^6*exp 1) := by
  have p := mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha k)
    (exp_le_exp.mpr (ha.trans ru)) (exp_pos _).le (by positivity)
  rw [norm_mul]
  refine (mul_le_mul (hu.trans p) hv (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [←kl,pow_add]
  ring

end Weighted

end Cubic
end Uniform
end HD44.Six
