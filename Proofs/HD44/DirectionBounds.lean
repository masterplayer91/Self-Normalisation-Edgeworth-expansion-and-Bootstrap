import HD44.RetainedGram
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

theorem unit_on (hd : On d I) (unit : ∑ j,d j^2 = 1) :
    ∑ j ∈ I,d j^2 = 1 := by
  rw [←unit]
  apply sum_subset (subset_univ _)
  intro j _ hj
  simp [hd j hj]

theorem dir_l1 (hd : On d I) (unit : ∑ j,d j^2 = 1) :
    (∑ j,|d j|)^2 ≤ I.card := by
  have eq : ∑ j ∈ I,|d j| = ∑ j, |d j| := by
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp [hd j hj]
  have h := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => |d j|)
  simpa only [one_mul,one_pow,sq_abs,unit_on hd unit,sum_const,nsmul_eq_mul,
    mul_one,eq] using h

theorem fourth_direction (reg : Regular P M Y) (hd : On d I) (unit : ∑ j,d j^2 = 1) :
    ∑ i,project (retained Y I) d i ^ 4 ≤ (I.card:ℝ)^2 * ((4+2*M)*n) := by
  let X := retained Y I
  have bound (i : Fin n) :
      (project X d i)^4 ≤ I.card * (∑ j ∈ I, X i j^4) := by
    rw [project_on X hd]
    have h := sum_mul_sq_le_sq_mul_sq I d (X i)
    rw [unit_on hd unit,one_mul] at h
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul]
    refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
    have g := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun j => X i j^2)
    simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,←pow_mul] using g
  refine (sum_le_sum fun i _ => bound i).trans ?_
  rw [← mul_sum,sum_comm]
  have t := sum_le_sum (s:=I) fun j _ => retained_four reg I j
  refine (mul_le_mul_of_nonneg_left t (Nat.cast_nonneg I.card)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul];ring

theorem project_gram (Y : Rows n p) (d : Vec p) :
    ∑ i,project Y d i^2 = ∑ j,∑ k, d j * gram Y j k * d k := by
  simp only [project,gram,sq,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intros;ring

theorem gram_error (Y : Rows n p) (d : Vec p) (_bp : 0 ≤ B) (ap : 0 ≤ a)
    (err : ∀ j k,a * |gram Y j k - n*correl P j k| ≤ B) :
    a * |(∑ i,project Y d i^2) - n*(∑ j,∑ k,d j*correl P j k*d k)| ≤
      B * (∑ j,|d j|)^2 := by
  rw [project_gram]
  simp only [mul_sum,←sum_sub_distrib]
  have h := mul_le_mul_of_nonneg_left
    (abs_sum_le_sum_abs (fun j => ∑ k,(d j * gram Y j k * d k -
      (n:ℝ)*(d j*correl P j k*d k))) univ) ap
  simp only [←sum_sub_distrib] at h
  refine h.trans ?_
  rw [sq,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro j _
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) ap).trans ?_
  rw [mul_sum,Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [show d j * gram Y j k * d k - (n:ℝ)*(d j*correl P j k*d k) =
    d j*(gram Y j k - n*correl P j k)*d k by ring,abs_mul,abs_mul]
  linarith only [mul_le_mul_of_nonneg_left (err j k) (show 0 ≤ |d j| * |d k| by positivity)]

theorem second_direction (reg : Regular P M Y) (law : spectralBounds P κ K)
    (hd : On d I) (unit : ∑ j,d j^2 = 1)
    (room : ((I.card:ℝ)+1) * coreBound n p M * I.card ≤ mu n p * (κ/2*n)) :
    κ/2*n ≤ ∑ i,project (retained Y I) d i ^ 2 := by
  have bp : 0 ≤ ((I.card:ℝ)+1) * coreBound n p M :=
    mul_nonneg (by positivity) (mul_nonneg (zero_le_one.trans (cm reg.mn)) (zero_le_one.trans size_lb))
  have h := (gram_error (retained Y I) d bp mu_pos.le (retained_gram reg I)).trans
    ((mul_le_mul_of_nonneg_left (dir_l1 hd unit) bp).trans room)
  have s := (law d).1
  rw [unit,mul_one] at s
  have t := le_of_mul_le_mul_left h mu_pos
  linarith only [(abs_le.mp t).1,mul_le_mul_of_nonneg_left s (Nat.cast_nonneg n)]

end Cubic
end Uniform
end HD44.Six
