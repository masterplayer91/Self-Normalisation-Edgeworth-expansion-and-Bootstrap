import SelfNormalized.Section818ScatterMGDef
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Scatter
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve
set_option maxHeartbeats 2000000

variable {n:ℕ} {ν:ProbabilityMeasure ℝ} {A B D L σ t r:ℝ}

theorem scatter_int (wt:weightClass ν B) (d:Vec n) (t r:ℝ) :
    Integrable (fun w=>exp (t*U d w + r*V d w)) (sample ν n):=by
  have hw:∀ᵐ w ∂sample ν n,∀ i,|w i|≤B:=ae_all_iff.mpr
    (fun i=>(sample_row_preserving ν i).quasiMeasurePreserving.ae wt.2.2)
  let S:=∑i,|d i| *B
  let T:=∑i,(|d i| *B)^2
  refine (integrable_const (exp (|t| *S+|r| *(T+1)))).mono'
    (by apply Measurable.aestronglyMeasurable;unfold U V;fun_prop) ?_
  filter_upwards [hw] with w hw
  have bd(i):|d i*w i|≤|d i| *B:=by
    rw [abs_mul];exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
  have u:|U d w|≤S:=(abs_sum_le_sum_abs ..).trans (sum_le_sum (fun i _=>bd i))
  have v:|V d w|≤T+1:=by
    refine (abs_sub ..).trans (add_le_add ?_ (abs_one.le))
    apply (abs_sum_le_sum_abs ..).trans
    refine sum_le_sum (fun i _=>?_ )
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (bd i) 2
  rw [Real.norm_eq_abs,abs_of_pos (exp_pos _),exp_le_exp]
  apply (le_abs_self _).trans
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left u (abs_nonneg _))
    (mul_le_mul_of_nonneg_left v (abs_nonneg _))

theorem exp_linear_price {x T:ℝ} (b:|x|≤T):
    |exp x-1| ≤ exp T*|x|:=by
  have hi:=exp_le_exp.mpr ((le_abs_self _).trans b)
  have tn:=(abs_nonneg x).trans b
  have en:=Real.one_le_exp tn
  apply abs_le.mpr
  constructor
  · have l:=mul_le_mul_of_nonneg_right en (abs_nonneg x)
    linarith only [l,Real.add_one_le_exp x,neg_le_abs x]
  have u:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_nonneg x)
  rw [←exp_add,add_neg_cancel,exp_zero] at u
  linarith only [u,mul_le_mul_of_nonneg_left (le_abs_self x) (exp_nonneg x),
    mul_le_mul_of_nonneg_right hi (abs_nonneg x)]

theorem exp_second_price {x T:ℝ} (b:|x|≤T):
    exp x - 1 - x ≤ exp T*x^2:=by
  have u:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (exp_nonneg x)
  rw [←exp_add,add_neg_cancel,exp_zero] at u
  have v:=mul_le_mul_of_nonneg_right (exp_linear_price b) (abs_nonneg x)
  rw [←abs_mul,mul_assoc,←sq,sq_abs] at v
  linarith only [u,v,le_abs_self ((exp x-1)*x)]

end OrdinaryWildThreeHalves.EvenFit.Scatter
