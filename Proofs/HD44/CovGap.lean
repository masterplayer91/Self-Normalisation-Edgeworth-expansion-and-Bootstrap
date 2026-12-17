import HD44.CovNoise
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

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {j k' : Fin p}

def gram (x : Rows n p) (j k : Fin p) := ∑ i,x i j*x i k
def tiny (x : Rows n p) : Rows n p := fun i j => core (Hcore n p) (x i j)

theorem gram_core (g : design P M x) (w : Fin n → ℝ) (hz : calm x M B w) (j k : Fin p) :
    mu n p*|gram (weighted (tiny x) w) j k -n*correl P j k| ≤
        boundNoise n p M B + coreBound n p M := by
  have id : mu n p * (gram (weighted (tiny x) w) j k - gram (tiny x) j k) =
      fluctuations (rowcoef x (mu n p) j k) w := by
    unfold gram fluctuations rowcoef pair weighted tiny
    rw [←sum_sub_distrib,mul_sum]
    apply sum_congr rfl; intros;ring
  rw [←abs_of_pos (mu_pos (n:=n) (p:=p)),←abs_mul,
    show gram (weighted (tiny x) w) j k - n*correl P j k =
      (gram (weighted (tiny x) w) j k - gram (tiny x) j k) +
      (gram (tiny x) j k - n*correl P j k) by ring,mul_add,id]
  refine (abs_add_le _ _).trans (add_le_add (hz j k) ?_)
  rw [abs_mul,abs_of_pos mu_pos];exact g.2.2 j k

theorem pair_diff (rs : goalRate n p < 1) (x : Rows n p) {w : Fin n → ℝ}
    (hw : ∀ i, |w i| ≤ B) (j k : Fin p) (i : Fin n) :
    |weighted (trim x) w i j * weighted (trim x) w i k -
     weighted (tiny x) w i j * weighted (tiny x) w i k| ≤
      B^2 * cutoff n p^2 * (marked (Hcore n p) j (x i) + marked (Hcore n p) k (x i)) := by
  have h := (abs_nonneg _).trans (hw i)
  have e : |weighted (trim x) w i j * weighted (trim x) w i k| ≤ B^2 * cutoff n p^2 := by
    have b (j) : |weighted (trim x) w i j| ≤ B*cutoff n p := by
      rw [weighted,abs_mul]
      exact mul_le_mul (hw i) (cap_core cut_pos.le _) (abs_nonneg _) h
    rw [abs_mul,←mul_pow,pow_two]
    exact mul_le_mul (b j) (b k) (abs_nonneg _) (mul_nonneg h cut_pos.le)
  by_cases z : Hcore n p < |x i j|
  · rw [show weighted (tiny x) w i j = 0 by simp [weighted,tiny,core,z], zero_mul,sub_zero,
      show marked (Hcore n p) j (x i) = 1 from if_pos z]
    exact e.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (mark_nn _ _)))
  by_cases y : Hcore n p < |x i k|
  · rw [show weighted (tiny x) w i k = 0 by simp [weighted,tiny,core,y], mul_zero,sub_zero,
      show marked (Hcore n p) k (x i) = 1 from if_pos y]
    exact e.trans (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (mark_nn _ _)))
  have a := not_lt.mpr ((le_of_not_gt z).trans (core_le_cut rs))
  have b := not_lt.mpr ((le_of_not_gt y).trans (core_le_cut rs))
  simp [weighted,trim,tiny,marked,core,z,y,a,b]

theorem gram_gap (rs : goalRate n p < 1) (g : design P M x)
    {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ B) (j k : Fin p) :
    |gram (weighted (trim x) w) j k - gram (weighted (tiny x) w) j k| ≤
      B^2 * cutoff n p^2 * (2*coreBound n p M/logInv n p) := by
  have z := sum_le_sum (s:=univ) (fun i _ => pair_diff rs x hw j k i)
  rw [←mul_sum,sum_add_distrib] at z
  rw [gram,gram,←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (z.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  apply (le_div_iff₀ (log_pos rs)).mpr
  change (number _ j x + number _ k x) * _ ≤ _
  linarith only [g.1 j,g.1 k]

end Mill
end HD44.Six
