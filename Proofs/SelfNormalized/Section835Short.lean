import SelfNormalized.Section835Cubic
open Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

/-- Normalization is made after restricting the numerator and its matching
quadratic sum to I. Neither of the full-sample shifts is recomputed. -/
def len (I : Finset (Fin n)) (y : Fin n → ℝ) := √(∑ i ∈ I, y i ^2)

def axis (I : Finset (Fin n)) (y : Fin n → ℝ) (i : Fin n) :=
  if i ∈ I then y i / len I y else 0

def ratioI (I : Finset (Fin n)) (y : Fin n → ℝ) :=
  (∑ i ∈ I, y i)/len I y

variable {I : Finset (Fin n)} {y : Fin n → ℝ}
theorem len_sq (I : Finset (Fin n)) (y : Fin n → ℝ) :
    len I y ^2 = ∑ i ∈ I, y i ^2 := sq_sqrt (sum_nonneg (fun _ _ => sq_nonneg _))

theorem axis_unit (pos : 0 < len I y) : ∑ i, (axis I y i)^2 = 1 := by
  calc
    _ = ∑ i ∈ I, (y i)^2/len I y ^2 := by
      symm
      apply sum_subset_zero_on_sdiff (subset_univ I)
      · intro i hi; simp [axis,(mem_sdiff.mp hi).2]
      · intro i hi; simp [axis,hi,div_pow]
    _ = _ := by simp only [div_eq_mul_inv,←sum_mul];rw [←div_eq_mul_inv];rw [←len_sq, div_self (by positivity)]

theorem axis_ratio (pos : 0 < len I y) (w : Fin n → ℝ) :
    ratioI univ (fun i => w i * axis I y i) = ratioI I (fun i => w i*y i) := by
  have a : ∑ i,w i * axis I y i = (∑ i ∈ I, w i*y i)/len I y := by
    rw [div_eq_mul_inv,sum_mul]
    symm
    apply sum_subset_zero_on_sdiff (subset_univ I)
    · intro i hi; simp [axis,(mem_sdiff.mp hi).2]
    · intro i hi; simp [axis,hi,div_pow,div_eq_mul_inv,mul_pow,mul_assoc]
  have b : ∑ i,(w i * axis I y i)^2 = (∑ i ∈ I,(w i*y i)^2)/len I y ^2 := by
    rw [div_eq_mul_inv,sum_mul]
    symm
    apply sum_subset_zero_on_sdiff (subset_univ I)
    · intro i hi; simp [axis,(mem_sdiff.mp hi).2]
    · intro i hi; simp [axis,hi,div_pow,div_eq_mul_inv,mul_pow,mul_assoc]
  unfold ratioI
  rw [a,show len univ (fun i => w i * axis I y i) =
      len I (fun i => w i*y i)/len I y from ?_,div_div_div_cancel_right₀ pos.ne']
  change √(∑ i,(w i*axis I y i)^2) = _
  rw [b,sqrt_div (sum_nonneg (fun _ _ => sq_nonneg _)),sqrt_sq pos.le]
  rfl

#print axioms axis_unit
#print axioms axis_ratio
end OrdinaryWildThreeHalves.Calibration.Endpoints
