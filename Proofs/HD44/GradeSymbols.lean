import HD44.GradeExpansion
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


def p2 (a b : ℂ) := a^2/2+b
def p3 (a b c : ℂ) := a^3/6+a*b+c
def p4 (a b c d : ℂ) := a^4/24+a^2*b/2+b^2/2+a*c+d
def p5 (a b c d : ℂ) := a^5/120+a^3*b/6+a*b^2/2+a^2*c/2+b*c+a*d
def partial5 (a b c d : ℂ) := 1+a+p2 a b+p3 a b c+p4 a b c d+p5 a b c d

theorem symbol_bounds (rn : 0 ≤ r)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r^2) (hc : ‖c‖ ≤ r^3) (hd : ‖d‖ ≤ r^4) :
    ‖p2 a b‖ ≤ 2*r^2 ∧ ‖p3 a b c‖ ≤ 3*r^3 ∧ ‖p4 a b c d‖ ≤ 5*r^4 ∧
    ‖p5 a b c d‖ ≤ 6*r^5 := by
  have a2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
  have a3 := pow_le_pow_left₀ (norm_nonneg _) ha 3
  have a4 := pow_le_pow_left₀ (norm_nonneg _) ha 4
  have a5 := pow_le_pow_left₀ (norm_nonneg _) ha 5
  have b2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
  have ab := mul_le_mul ha hb (norm_nonneg _) rn
  have a2b := mul_le_mul a2 hb (norm_nonneg _) (by positivity)
  have a3b := mul_le_mul a3 hb (norm_nonneg _) (by positivity)
  have ab2 := mul_le_mul ha b2 (sq_nonneg _) rn
  have ac := mul_le_mul ha hc (norm_nonneg _) rn
  have a2c := mul_le_mul a2 hc (norm_nonneg _) (by positivity)
  have bc := mul_le_mul hb hc (norm_nonneg _) (by positivity)
  have ad := mul_le_mul ha hd (norm_nonneg _) rn
  unfold p2 p3 p4 p5
  refine ⟨?_,?_,?_,?_⟩
  · refine (norm_add_le ..).trans ?_
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    linarith [pow_nonneg rn 2]
  · refine ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)).trans ?_
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    linarith [pow_nonneg rn 3]
  · refine ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)) le_rfl)).trans ?_
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    linarith [pow_nonneg rn 4]
  · refine ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (norm_add_le ..) le_rfl)) le_rfl)) le_rfl)) le_rfl)).trans ?_
    simp only [norm_mul,norm_div,norm_pow,Complex.norm_ofNat]
    linarith [pow_nonneg rn 5]

end Weighted

end Cubic
end Uniform
end HD44.Six
