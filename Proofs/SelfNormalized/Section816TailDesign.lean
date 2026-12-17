import SelfNormalized.Section816TailCore
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators
noncomputable section
namespace OrdinaryWildThreeHalves.Section811.Tail
variable {n p:ℕ}
set_option maxHeartbeats 1700000

def inflated (B H : ℝ) := 2*(1+H)*B
def coeff (B b : ℝ) := b*(1+4*(2*B)^3)
def cost (C s : ℝ) (n : ℕ) := 4*C*(1+s)^3*(2/√n)^3

def envelope (B C s H : ℝ) (x : Rows n p) (j : Fin p) :=
  (2*(1+C)*exp (-(s^2)/2)/(1+s))*exp (∑i,millsRow (coeff B (cost C s n)) H (x i j))

theorem compare_row {B b H y t : ℝ} (bn : 0 ≤ b) (bp : 0 ≤ B) (hp : 0 ≤ H)
    (cap : b*(1+inflated B H ^3) ≤ 2) (val : |y| ≤ 2*(1+|t|)*B) :
    millsRow b (inflated B H) y ≤ millsRow (coeff B b) H t := by
  by_cases ht : |t| ≤ H
  · have hy : |y| ≤ inflated B H :=
      val.trans (mul_le_mul_of_nonneg_right (by linarith only [ht]) bp)
    unfold millsRow; rw [if_pos ht, if_pos hy]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add_left
      (pow_le_pow_left₀ (abs_nonneg _) val 3) 1) bn)
    have q : (1+|t|)^3 ≤ 4*(1+|t|^3) := by
      nlinarith only [mul_nonneg (sq_nonneg (|t|-1)) (add_nonneg zero_le_one (abs_nonneg t))]
    unfold coeff
    rw [show 2*(1+|t|)*B = 2*B*(1+|t|) by ring, mul_pow]
    have a := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ (2*B)^3)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [a,pow_nonneg (abs_nonneg t) 3]) bn
  · unfold millsRow; rw [if_neg ht]; change millsRow b (inflated B H) y ≤ 2
    have ib : 0 ≤ inflated B H := by unfold inflated; positivity
    exact (le_abs_self _).trans ((millsRow_bounded bn ib y).2.trans (max_le le_rfl cap))

theorem second_resampling (x : Rows n p) (j : Fin p) (w v : Vec n) :
    column (resample (resample x w) v) j =
      partialSN univ (fun i => v i * (row x w j i - (∑k,row x w j k) / n)) := by
  let c := fun j => norm (mu x j)
  have id (i) : row x w j i = c j * resample x w i j := by
    unfold row design c resample mu; ring
  rw [← column_positive_scale _ c _ (norm_pos _)]
  have h (i) : c j * resample (resample x w) v i j =
      v i * (row x w j i - (∑k,row x w j k) / n) := by
    simp_rw [id]; rw [←Finset.mul_sum];unfold resample;ring
  unfold column partialSN
  simp only [h]

/-- A deterministic, parent-only envelope for the second resampling law.
No cap is imposed on the sample mean or the entries of a marked column. -/
theorem outer_bound [NeZero n] (ν : ProbabilityMeasure ℝ) {B C δ : ℝ}
    (bn:0≤B) (cn:0≤C) (mills:BoundedDesignMills ν δ C)
    (P:ProbabilityMeasure (Vec p)) (j:Fin p)
    {H₀ H M κ K s:ℝ} (ho:1≤H₀) (nest:H₀≤H) (loss:M/H₀^2≤1/8) (data:dataClass P M κ K)
    (x:Rows n p) (good:x∉centerGramBad P j H₀) (w:Vec n) (hw : ∀i, |w i|≤B)
    (hq : |quadQ (trim x j H₀) w|≤n/8)
    (hl : |linW (trim x j H₀) w|≤n/8) (so:1≤s)
    (cap:(1+s)*((2/√n)*(1+inflated B H))≤δ)
    (small:cost C s n*(1+inflated B H^3)≤2) :
    (sample ν n).real {v|s < column (resample (resample x w) v) j} ≤ envelope B C s H x j := by
  have sn := zero_le_one.trans so
  have hn := zero_le_one.trans (ho.trans nest)
  let y := row x w j
  let a := (∑i,y i)/n
  have g := gram P j ho loss data x good w hw hq hl a
  have e : inflated B H₀ ≤ inflated B H :=
    mul_le_mul_of_nonneg_right (by linarith only [nest]) bn
  have t := ordinary_fitted_mills_from_design ν cn mills y a so e g cap
  apply le_trans (measureReal_mono ?_) (t.trans ?_)
  · intro v hv
    change s < column (resample (resample x w) v) j at hv
    rw [second_resampling] at hv
    exact hv.le
  · unfold envelope
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    exact sum_le_sum fun i _ => compare_row (show 0 ≤ cost C s n by unfold cost;positivity)
      bn hn small (row_le hw j i)
end OrdinaryWildThreeHalves.Section811.Tail
