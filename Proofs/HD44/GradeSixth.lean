import HD44.GradeRemainder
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


theorem small_row (rn : 0 ≤ r) (ru : r ≤ 1)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r^2) (hc : ‖c‖ ≤ r^3) (hd : ‖d‖ ≤ r^4) :
    ‖Complex.exp (a+b+c+d) - partial5 a b c d‖ ≤ (9*exp 1+27*exp 4)*r^6 := by
  have ea := (Complex.norm_exp_le_exp_norm a).trans (exp_le_exp.mpr (ha.trans ru))
  have h1 := (rem6 a).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha 6)
      (exp_le_exp.mpr (ha.trans ru)) (exp_pos _).le (by positivity))
  have cd : ‖c+d‖ ≤ 2*r^3 := by
    refine (norm_add_le ..).trans ?_
    linarith only [hc,hd,pow_le_pow_of_le_one rn ru (show 3 ≤ 4 by decide)]
  have z : ‖b+c+d‖ ≤ 3*r^2 := by
    rw [add_assoc]
    refine (norm_add_le ..).trans ?_
    linarith only [hb,cd,pow_le_pow_of_le_one rn ru (show 2 ≤ 3 by decide)]
  have h2 := (taylor2 (b+c+d)).trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) z 3)
    (exp_le_exp.mpr (show ‖b+c+d‖ ≤ 3 by nlinarith)) (exp_pos _).le (by positivity))
  have v : ‖d+b^2/2‖ ≤ 2*r^4 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_div,Complex.norm_ofNat,norm_pow]
    linarith only [hd,pow_le_pow_left₀ (norm_nonneg _) hb 2,pow_nonneg rn 4]
  have bc : ‖b*c‖ ≤ 1*r^5 := by
    rw [norm_mul]
    exact (mul_le_mul hb hc (norm_nonneg _) (sq_nonneg _)).trans_eq (by ring)
  have u : ‖b*d+(c+d)^2/2‖ ≤ 3*r^6 := by
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_div,Complex.norm_ofNat,norm_pow]
    linarith only [mul_le_mul hb hd (norm_nonneg _) (sq_nonneg _),
      pow_le_pow_left₀ (norm_nonneg _) cd 2]
  have h' := mul_le_mul ea h2 (norm_nonneg _) (exp_pos _).le
  have j := mul_le_mul ea u (norm_nonneg _) (exp_pos _).le
  rw [←norm_mul] at h' j
  rw [weighted_split]
  refine (sum7 h1 h' (tail_factor rn ru ha (rem4 a) (show ‖b‖ ≤ 1*r^2 by simpa using hb) rfl)
    (tail_factor rn ru ha (taylor2 a) (show ‖c‖ ≤ 1*r^3 by simpa using hc) rfl)
    (tail_factor rn ru ha (rem2 a) v rfl) (tail_factor rn ru ha (rem1 a) bc rfl) j).trans_eq ?_
  rw [show (4:ℝ) = 1+3 by norm_num,Real.exp_add]
  ring

theorem weighted_sixth (rn : 0 ≤ r)
    (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r^2) (hc : ‖c‖ ≤ r^3) (hd : ‖d‖ ≤ r^4)
    (hs : ‖a+b+c+d‖ ≤ e) :
    ‖Complex.exp (a+b+c+d) - partial5 a b c d‖ ≤
      (9*exp 1+27*exp 4+18+exp e)*r^6 := by
  rcases le_total r 1 with ru|ru
  · exact (small_row rn ru ha hb hc hd).trans (mul_le_mul_of_nonneg_right
      (by linarith [exp_pos e]) (by positivity))
  have a6 := le_self_pow₀ ru (show (6:ℕ) ≠ 0 by decide)
  obtain ⟨b2,b3,b4,b5⟩ := symbol_bounds rn ha hb hc hd
  have mx : ‖partial5 a b c d‖ ≤ 18*r^6 := by
    have i := sum7 (show ‖(0:ℂ)‖ ≤ 0 by simp) (show ‖(1:ℂ)‖ ≤ 1 by simp) ha b2 b3 b4 b5
    rw [zero_add] at i
    unfold partial5
    linarith only [i,ru,a6,pow_le_pow_right₀ ru (show 2 ≤ 6 by decide),
      pow_le_pow_right₀ ru (show 3 ≤ 6 by decide),pow_le_pow_right₀ ru (show 4 ≤ 6 by decide),
      pow_le_pow_right₀ ru (show 5 ≤ 6 by decide)]
  have es := (Complex.norm_exp_le_exp_norm _).trans (exp_le_exp.mpr hs)
  refine (norm_sub_le ..).trans ((add_le_add es mx).trans ?_)
  linarith only [le_mul_of_one_le_right (exp_pos e).le (ru.trans a6),
    show 0 ≤ (9*exp 1+27*exp 4)*r^6 by positivity]

end Weighted

end Cubic
end Uniform
end HD44.Six
