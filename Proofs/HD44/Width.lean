import HD44.Cutoff
import HD44.LocalData
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open GaussianPair

def slack (M : ℝ) := ((4+2*M+2)*(1+(4:ℝ)^2)+(4+2*M)) + 4^2*(2*(4+2*M))

theorem width_small (mn : 0 ≤ M) (cp : 0 < C)
    (r : goalRate n p < exp (-(slack M/C))^4) :
    widthGram n p M 4 ≤ C := by
  have e := eps_pos (n:=n) (p:=p)
  have f : 0 < slack M := by unfold slack; positivity
  have v := div_pos f cp
  have q : eps n p < exp (-(slack M/C)) := by
    rw [←rate_eq] at r
    by_contra! h
    exact (not_le.mpr r) (pow_le_pow_left₀ (exp_nonneg _) h 4)
  have l := log_lt_log e q
  rw [Real.log_exp] at l
  have lp : slack M/C < logInv n p := by unfold logInv;linarith
  have t : eps n p ≤ 1/(slack M/C) := by
    rw [exp_neg] at q
    rw [one_div]
    exact q.le.trans (inv_anti₀ v
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))
  have w := div_le_div_of_nonneg_left (by positivity : (0:ℝ) ≤ 4^2*(2*(4+2*M))) v lp.le
  unfold widthGram
  refine (add_le_add (mul_le_mul_of_nonneg_left t (by positivity)) w).trans_eq ?_
  rw [←mul_div_assoc,mul_one,←add_div]
  change slack M / (slack M / C) = C
  field_simp

def tolerance (η K : ℝ) := min (1/2) (stepSize η / 4 / locationCost η K)
def limit (η M K : ℝ) :=
  min (exp (-(slack M/tolerance η K))^4) ((min (exp (-1)) ((4+2*M)⁻¹))^4)

theorem cost_pos (en : 0 < η) (K : ℝ) : 0 < locationCost η K := by
  have a := dens0_pos
  have b : 0 < intensity η K := zero_lt_one.trans_le intensity_one
  have c := level_pos en
  unfold locationCost; positivity
theorem limit_pos (η M K : ℝ) (mn : 0 ≤ M) : 0 < limit η M K := by
  unfold limit; positivity

theorem select (mn : 0 ≤ M) (en : 0 < η) (kn : 0 ≤ κ) (kp : 0 < K)
    (std : standardRows P) (spec : spectralBounds P κ K) (r : goalRate n p < limit η M K) :
    ∃ s, Location n p s (locationCost η K) ∧ p*gaussTail s ≤ locationCost η K ∧
      lowerChart P n M 4 s η := by
  unfold limit at r
  obtain ⟨r1,r2⟩ := lt_min_iff.mp r
  have tp := cost_pos en K
  have cp : 0 < tolerance η K := lt_min (by norm_num) (div_pos
    (div_pos (step_pos en) (by norm_num)) tp)
  have z := width_small mn cp r1
  unfold tolerance at z
  obtain ⟨small,size⟩ := le_min_iff.mp z
  obtain ⟨s,loc,t,atS⟩ := scalar_cut en n p (smallness mn r2).1.le K
  refine ⟨s,loc,t,chart spec std kn kp en.le atS loc small ?_⟩
  rw [mul_comm];exact (le_div_iff₀ tp).mp size

end Mill
end HD44.Six
