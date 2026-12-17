import HD44.DirectionBounds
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

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

variable {I : Finset (Fin p)} {d : Vec p}

def frequency (Y : Rows n p) (d : Vec p) (y : ℝ) : Vec n :=
  fun i => (y/√(n:ℝ)) * project (trim Y) d i

theorem freq_project (reg : Regular P M Y) (hd : On d I) (y : ℝ) (i : Fin n) :
    y^2/n * (project (retained Y I) d i)^2 ≤ (frequency Y d y i)^2 := by
  rw [frequency,mul_pow,div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left (proj_agree reg.rs hd i) (by positivity)

theorem dir_l1_general (hd : On d I) :
    (∑ j,|d j|)^2 ≤ I.card * (∑ j,d j^2) := by
  have eq : ∑ j ∈ I,|d j| = ∑ j, |d j| := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp [hd j hj]
  have eq' : ∑ j ∈ I,d j^2 = ∑ j,d j^2 := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp [hd j hj]
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => |d j|)
  simpa only [one_mul,one_pow,sq_abs,eq',sum_const,nsmul_eq_mul,mul_one,eq] using h

theorem freq_energy (reg : Regular P M Y) (law : spectralBounds P κ K)
    (hd : On d I) (size : (I.card:ℝ) ≤ Dsize n p) :
    tiltEnergy (frequency Y d 1) ≤ (K+1)*(∑ j,d j^2) := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  have cl (j k : Fin p) : Dsize n p * |gram (trim Y) j k - n*correl P j k| ≤ n := by
    have e := (close_trimmed reg.rs reg.reg reg.mn (by norm_num : (1:ℝ) ≤ 4) j k).trans reg.width
    rw [show gram (trim Y) j k - n*correl P j k =
      (gram (trim Y) j k/n - correl P j k)*n by field_simp, abs_mul, abs_of_pos np]
    linarith [mul_le_mul_of_nonneg_right e np.le]
  have z := gram_error (trim Y) d np.le dp.le cl
  have a := z.trans (mul_le_mul_of_nonneg_left ((dir_l1_general hd).trans
    (mul_le_mul_of_nonneg_right size (by positivity))) np.le)
  rw [mul_left_comm (n:ℝ) (Dsize n p)] at a
  have b := (abs_le.mp (le_of_mul_le_mul_left a dp)).2
  simp only [tiltEnergy,frequency,mul_pow,div_pow,one_pow,
    Real.sq_sqrt (Nat.cast_nonneg _),←mul_sum,one_div,←div_eq_inv_mul]
  rw [←sum_div,div_le_iff₀ np]
  linarith only [b,mul_le_mul_of_nonneg_left (law d).2 np.le]

theorem real_gain (kp : 0 < K) (_hp : 0 < H) (xp : 0 < x) (np : 0 < N) (yp : 0 < y) :
    max (H*K^2*x^2/y^2) (H*K^6*x^2/N) * (N*min (y^2/N) (1/K^4)) =
      H*(K^2*x^2) := by
  rw [mul_min_of_nonneg _ _ np.le, mul_div_cancel₀ _ np.ne']
  rcases le_total (y^2) (N*(1/K^4)) with h|h
  · rw [min_eq_left h,max_eq_left]
    · field_simp;ring
    · rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)] at h
      rw [div_le_div_iff₀ np (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ H*K^2*x^2 by positivity)]
  · rw [min_eq_right h,max_eq_right]
    · field_simp;ring
    · rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
      rw [div_le_div_iff₀ (by positivity) np]
      linarith only [mul_le_mul_of_nonneg_left h (show 0 ≤ H*K^2*x^2 by positivity)]

theorem sampling_cap {c₀ : ℝ} (kp : 0 < K) (_hp : 0 < H) (xp : 0 < x)
    (np : 0 < N) (cp : 0 < c₀) (lo : c₀*K*x^3 ≤ y)
    (h1 : H ≤ c₀^2*x^2) (h2 : H*K^6*(x^2)^2 ≤ N) :
    max (H*K^2*x^2/y^2) (H*K^6*x^2/N) * (x^2)^2 ≤ x^2 := by
  have yp := lt_of_lt_of_le (by positivity : 0 < c₀*K*x^3) lo
  rw [max_mul_of_nonneg _ _ (sq_nonneg _)]
  apply max_le
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have u := pow_le_pow_left₀ (by positivity) lo 2
    linarith only [mul_le_mul_of_nonneg_left h1 (show 0 ≤ K^2*x^6 by positivity),
      mul_le_mul_of_nonneg_left u (sq_nonneg x)]
  · rw [div_mul_eq_mul_div,div_le_iff₀ np]
    linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg x)]

end Cubic
end Uniform
end HD44.Six
