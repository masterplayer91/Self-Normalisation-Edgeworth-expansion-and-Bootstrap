import HD44.GradeThree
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


variable {ι : Type} [Fintype ι]

theorem local_exp (a b : ℂ) :
    ‖Complex.exp a+b‖ ≤ exp (‖a‖+‖b‖) := by
  rw [Real.exp_add]
  have ea := Real.one_le_exp (norm_nonneg a)
  have eb := Real.add_one_le_exp ‖b‖
  refine (norm_add_le ..).trans ?_
  linarith only [Complex.norm_exp_le_exp_norm a,
    mul_le_mul_of_nonneg_left eb (exp_pos ‖a‖).le,mul_le_mul_of_nonneg_right ea (norm_nonneg b)]

theorem prod_error (H R : ι → ℂ) (S : Finset ι) :
    ‖(∏ i ∈ S,(Complex.exp (H i)+R i)) - Complex.exp (∑ i ∈ S,H i)‖ ≤
      exp (∑ i ∈ S,(‖H i‖+‖R i‖))*(∑ i ∈ S,‖R i‖) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S ni ih =>
    rw [prod_insert ni,sum_insert ni,sum_insert ni,sum_insert ni,Complex.exp_add,exp_add]
    let A := Complex.exp (H i)+R i
    let B := ∏ j ∈ S,(Complex.exp (H j)+R j)
    let C := Complex.exp (∑ j ∈ S,H j)
    let x := exp (‖H i‖+‖R i‖)
    let y := exp (∑ j ∈ S,(‖H j‖+‖R j‖))
    let z := ∑ j ∈ S,‖R j‖
    have e : ‖C‖ ≤ y := (Complex.norm_exp_le_exp_norm _).trans
      (exp_le_exp.mpr ((norm_sum_le S H).trans
        (sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _))))
    have xp : 1 ≤ x := one_le_exp (by positivity)
    have yp : 0 < y := exp_pos _
    have g : A*B - Complex.exp (H i)*C = A*(B-C)+R i*C := by unfold A;ring
    change ‖A*B-Complex.exp (H i)*C‖ ≤ x*y*(‖R i‖+z)
    rw [g]
    refine (norm_add_le ..).trans ?_
    rw [norm_mul,norm_mul]
    have h : ‖A‖*‖B-C‖ ≤ x*(y*z) :=
      mul_le_mul (local_exp ..) ih (norm_nonneg _) (zero_le_one.trans xp)
    have h' : ‖C‖ ≤ x*y := e.trans (le_mul_of_one_le_left yp.le xp)
    linarith only [h,mul_le_mul_of_nonneg_left h' (norm_nonneg (R i))]

theorem factor_row (f a b c d : ℂ) :
    f = Complex.exp a * (Complex.exp (rowH a b c d) + defect f a b c d) := by
  rw [defect,mul_add,←mul_assoc,←Complex.exp_add a (-a),add_neg_cancel,Complex.exp_zero,one_mul,
    Complex.exp_add]
  ring

theorem sum_expansion (F A B C D : ι → ℂ) :
    let H := fun i => rowH (A i) (B i) (C i) (D i)
    let R := fun i => defect (F i) (A i) (B i) (C i) (D i)
    ‖(∏ i,F i) - Complex.exp (∑ i,A i)*Complex.exp (∑ i,H i)‖ ≤
      exp (∑ i,A i).re * (exp (∑ i,(‖H i‖+‖R i‖))*(∑ i,‖R i‖)) := by
  intro H R
  have eq : ∏ i,F i =
      Complex.exp (∑ i,A i)*(∏ i, (Complex.exp (H i)+R i)) := by
    rw [Complex.exp_sum,←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    exact factor_row ..
  rw [eq,←mul_sub,norm_mul,Complex.norm_exp]
  exact mul_le_mul_of_nonneg_left (prod_error H R _) (exp_pos _).le

end Weighted

end Cubic
end Uniform
end HD44.Six
