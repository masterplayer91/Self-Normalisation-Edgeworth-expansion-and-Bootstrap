import HD44.IncidenceSum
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


/-- The four arguments stand for the row coefficients of degrees two
through five. Each of the two quadratic corrections belongs to one row. -/
def h2 (a c : ℂ) := c - a^2/2
def h3 (a b d : ℂ) := d - a*b
def rowH (a b c d : ℂ) := b + h2 a c + h3 a b d
def defect (f a b c d : ℂ) := Complex.exp (-a) * (f - Complex.exp (a + rowH a b c d))

theorem bound2 (ha : ‖a‖ ≤ r^2) (hc : ‖c‖ ≤ r^4) : ‖h2 a c‖ ≤ 2*r^4 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_div,Complex.norm_ofNat,norm_pow]
  linarith only [hc,pow_le_pow_left₀ (norm_nonneg a) ha 2, pow_nonneg (sq_nonneg r) 2]

theorem bound3 (ha : ‖a‖ ≤ r^2) (hb : ‖b‖ ≤ r^3) (hd : ‖d‖ ≤ r^5) :
    ‖h3 a b d‖ ≤ 2*r^5 := by
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul]
  linarith only [hd,mul_le_mul ha hb (norm_nonneg _) (sq_nonneg _)]

theorem row_split (a b c d : ℂ) :
    let w := a+rowH a b c d
    Complex.exp w - (1+a+b+c+d) =
      (Complex.exp w - (1+w+w^2/2)) + ((h2 a c+h3 a b d)*(w+(a+b))+b^2)/2 := by
  dsimp only [rowH,h2,h3];ring

theorem taylor2 (z : ℂ) :
    ‖Complex.exp z - (1+z+z^2/2)‖ ≤ ‖z‖^3*exp ‖z‖ := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
  norm_num [sum_range_succ,Nat.factorial] at h
  exact h

def rowConstant := 216*exp 6 + 17

theorem exp_row (rn : 0 ≤ r) (ru : r ≤ 1)
    (ha : ‖a‖ ≤ r^2) (hb : ‖b‖ ≤ r^3) (hc : ‖c‖ ≤ r^4) (hd : ‖d‖ ≤ r^5) :
    ‖Complex.exp (a+rowH a b c d) - (1+a+b+c+d)‖ ≤ rowConstant*r^6 := by
  let w := a+rowH a b c d
  have b2 := bound2 ha hc
  have b3 := bound3 ha hb hd
  have hi : ‖h2 a c+h3 a b d‖ ≤ 4*r^4 := by
    refine (norm_add_le ..).trans ?_
    linarith only [b2,b3,pow_le_pow_of_le_one rn ru (show 4 ≤ 5 by decide)]
  have ab : ‖a+b‖ ≤ 2*r^2 := by
    refine (norm_add_le ..).trans ?_
    linarith only [ha,hb,pow_le_pow_of_le_one rn ru (show 2 ≤ 3 by decide)]
  have val : ‖w‖ ≤ 6*r^2 := by
    rw [show w = a+b+(h2 a c+h3 a b d) by unfold w rowH;ring]
    refine (norm_add_le ..).trans ?_
    linarith only [ab,hi,pow_le_pow_of_le_one rn ru (show 2 ≤ 4 by decide)]
  have sz : ‖w‖ ≤ 6 := by linarith [pow_le_of_le_one rn ru (show (2:ℕ) ≠ 0 by decide)]
  have s : ‖w+(a+b)‖ ≤ 8*r^2 := by linarith [norm_add_le w (a+b)]
  have er := (taylor2 w).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) val 3) (exp_le_exp.mpr sz) (exp_pos _).le (by positivity))
  rw [row_split]
  have cross : ‖((h2 a c+h3 a b d)*(w+(a+b))+b^2)/2‖ ≤ 33*r^6/2 := by
    rw [norm_div,Complex.norm_ofNat]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_pow]
    linarith only [mul_le_mul hi s (norm_nonneg _) (by positivity),
      pow_le_pow_left₀ (norm_nonneg _) hb 2]
  refine (norm_add_le ..).trans ((add_le_add er cross).trans ?_)
  unfold rowConstant;linarith only [pow_nonneg rn 6]

theorem row_error (rn : 0 ≤ r) (ru : r ≤ 1)
    (ha : ‖a‖ ≤ r^2) (hb : ‖b‖ ≤ r^3) (hc : ‖c‖ ≤ r^4) (hd : ‖d‖ ≤ r^5)
    (hf : ‖f-(1+a+b+c+d)‖ ≤ e) :
    ‖defect f a b c d‖ ≤ exp 1*(e+rowConstant*r^6) := by
  rw [defect,norm_mul]
  have ea : ‖Complex.exp (-a)‖ ≤ exp 1 := (Complex.norm_exp_le_exp_norm _).trans
    (exp_le_exp.mpr (by rw [norm_neg];exact ha.trans ((pow_le_of_le_one rn ru (show (2:ℕ) ≠ 0 by decide)).trans ru)))
  refine mul_le_mul ea ?_ (norm_nonneg _) (exp_pos _).le
  exact (norm_sub_le_norm_sub_add_norm_sub f (1+a+b+c+d) _).trans
    (add_le_add hf ((norm_sub_rev ..).trans_le (exp_row rn ru ha hb hc hd)))

end Weighted

end Cubic
end Uniform
end HD44.Six
