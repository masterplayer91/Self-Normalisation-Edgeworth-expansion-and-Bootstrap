import HD44.CovGap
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

def widthGram (n p : ℕ) (M B : ℝ) :=
  ((4+2*M+2)*(1+B^2)+(4+2*M))*eps n p + B^2*(2*(4+2*M))/logInv n p

def closeGram (P : RowLaw p) (M B : ℝ) (y : Rows n p) :=
  ∀ j k, Dsize n p * |gram y j k / n - correl P j k| ≤ widthGram n p M B

theorem close_weighted (rs : goalRate n p < 1) (g : design P M x)
    {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ B) (hz : calm x M B w) :
    closeGram P M B (weighted (trim x) w) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have l := log_pos rs
  have u : 0 < mu n p := mu_pos
  intro j k
  have z := mul_le_mul_of_nonneg_left (gram_core g w hz j k) u.le
  have q := mul_le_mul_of_nonneg_left (gram_gap rs g hw j k) (sq_nonneg (mu n p))
  have v := mul_le_mul_of_nonneg_left (abs_sub_le (gram (weighted (trim x) w) j k)
    (gram (weighted (tiny x) w) j k) ((n:ℝ)*correl P j k)) (sq_nonneg (mu n p))
  have e : mu n p^2 * (B^2*cutoff n p^2*(2*coreBound n p M/logInv n p)) =
        B^2*(2*(4+2*M))/logInv n p := by
    rw [cutoff,div_pow,Real.sq_sqrt np.le,coreBound]
    rw [show mu n p^2 = Dsize n p/n from (eq_div_iff np.ne').mpr
      ((mul_comm _ _).trans mu_sq)]
    field_simp
    <;> ring
  rw [e] at q
  have f : mu n p*(boundNoise n p M B+coreBound n p M) =
      ((4+2*M+2)*(1+B^2)+(4+2*M))*eps n p := by
    unfold boundNoise coreBound eps
    rw [←mu_sq];ring
  rw [f] at z
  have id (x y : ℝ) : Dsize n p * |x/n-y| = mu n p^2 * |x-n*y| := by
    rw [←mu_sq,show x/n-y = (x-n*y)/n by field_simp,abs_div,abs_of_pos np]
    field_simp; ring
  rw [id,widthGram]
  linarith only [v,q,z]

theorem close_trimmed (rs : goalRate n p < 1) (g : design P M x)
    (mn : 0 ≤ M) (bo : 1 ≤ B) : closeGram P M B (trim x) := by
  let w : Fin n → ℝ := fun _ => 1
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have e : calm x M B w := by
    intro j k
    simp only [w,fluctuations,one_pow,sub_self,mul_zero,sum_const_zero,abs_zero,boundNoise,coreBound]
    positivity
  have eq : weighted (trim x) w = trim x := by ext; simp [weighted,w]
  rw [←eq]
  exact close_weighted rs g (fun _ => by simpa [w]) e

end Mill
end HD44.Six
