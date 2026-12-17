import HD44.Smooth
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Correction
open Mill
variable [NeZero n] [NeZero p] {x : Rows n p}

def z (x : Rows n p) (j : Fin p) (i : Fin n) := mu n p * trim x i j
def Energy (x : Rows n p) := ∀ j, (∑ i,z x j i ^ 2) ≤ 2*Dsize n p
def v3 (x : Rows n p) (j k l : Fin p) := ∑ i,z x j i * (z x k i*z x l i)
def v4 (x : Rows n p) (j k l m : Fin p) :=
   ∑ i,z x j i * (z x k i*z x l i*z x m i)

theorem cc_nn (x : Rows n p) (j : Fin p) : 0 ≤ columnCost x j := by
  unfold columnCost widthScale; positivity

theorem from_design (std : standardRows P) (mn : 0 ≤ M) (g : Mill.design P M x)
    (rs : goalRate n p < 1) (small : widthGram n p M 4 ≤ 1) : Energy x := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  intro j
  have e := ((le_mul_of_one_le_left (abs_nonneg _) size_lb).trans
    (close_trimmed rs g mn (by norm_num : (1:ℝ) ≤ 4) j j)).trans small
  rw [(std j).2] at e
  have q : gram (trim x) j j / n ≤ 2 := by linarith [(abs_le.mp e).2]
  have u := mul_le_mul_of_nonneg_left ((div_le_iff₀ np).mp q) (sq_nonneg (mu n p))
  simp only [gram, ←sq] at u
  simp only [z, mul_pow, ←mul_sum]
  rw [←mu_sq]
  linarith only [u]

theorem sixth (x : Rows n p) (j : Fin p) :
    Dsize n p ^ 3 * (∑ i, z x j i ^ 6) ≤ columnCost x j := by
  have hz (i : Fin n) : trim x i j ^ 6 ≤ x i j ^ 6 := by
    unfold trim core; split
    · simp;positivity
    exact le_rfl
  have id : Dsize n p^3 * mu n p ^6 = widthScale n p := by
    unfold widthScale mu
    rw [show (6:ℕ)=2*3 from rfl,pow_mul (√(Dsize n p/(n:ℝ))),
       Real.sq_sqrt (div_nonneg (zero_le_one.trans size_lb) (Nat.cast_nonneg _))]
    ring
  simp only [z, mul_pow, ←mul_sum]
  rw [←mul_assoc,id]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => hz i))
    (by unfold widthScale; positivity)

theorem triple (a b c : ℝ) :
    (a*b*c)^2 ≤ a^6+b^6+c^6 := by
  let m := max (a^2) (max (b^2) (c^2))
  have ap : a^2 ≤ m := le_max_left _ _
  have bp : b^2 ≤ m := le_max_of_le_right (le_max_left _ _)
  have cp : c^2 ≤ m := le_max_of_le_right (le_max_right _ _)
  have mp := (sq_nonneg a).trans ap
  rw [mul_pow,mul_pow]
  refine (mul_le_mul (mul_le_mul ap bp (sq_nonneg _) mp) cp (sq_nonneg _)
    (mul_nonneg mp mp)).trans ?_
  rcases le_total (max (b^2) (c^2)) (a^2) with e|e
  · unfold m; rw [max_eq_left e]; nlinarith only [show 0 ≤ b^6 by positivity,show 0 ≤ c^6 by positivity]
  unfold m;rw [max_eq_right e]
  rcases le_total (b^2) (c^2) with l|l
  · rw [max_eq_right l];nlinarith only [show 0 ≤ b^6 by positivity,show 0 ≤ a^6 by positivity]
  rw [max_eq_left l];nlinarith only [show 0 ≤ c^6 by positivity,show 0 ≤ a^6 by positivity]

theorem three_six (x : Rows n p) (j k l : Fin p) :
    Dsize n p^3 * ∑ i, (z x j i*z x k i*z x l i)^2 ≤
    columnCost x j+columnCost x k+columnCost x l := by
  have b := sum_le_sum (s:=univ) fun i _ => triple (z x j i) (z x k i) (z x l i)
  rw [sum_add_distrib,sum_add_distrib] at b
  have d := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  linarith only [mul_le_mul_of_nonneg_left b (pow_pos d 3).le,sixth x j,sixth x k,sixth x l]

end Correction
end HD44.Six
