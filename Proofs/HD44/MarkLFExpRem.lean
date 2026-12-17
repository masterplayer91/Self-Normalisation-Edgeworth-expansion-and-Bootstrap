import HD44.MarkLFCeiling
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}

variable {N : ℕ} {q : ι → ℕ} {w : Vec n}

theorem exp_remainder {x : ℂ} (gn : 0 ≤ G) (nl : D ≤ N) (dl : 1 ≤ D)
    (small : ‖x‖ ≤ exp (-(G+2))*D) :
    ‖Complex.exp x - expPartial N x‖ ≤ exp (-G*D) := by
  have dp := zero_lt_one.trans_le dl
  have el : exp (-(G+2)) ≤ 1/2 := by
    rw [exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (G+2)])
  have sn : ‖x‖ / (N.succ:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity : 0 < (N.succ:ℝ))]
    push_cast
    linarith only [small,mul_le_mul_of_nonneg_right el dp.le,nl]
  refine (Complex.exp_bound' sn).trans ?_
  refine (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) small N) (by positivity))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_pow,mul_div_assoc,←exp_nat_mul]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (pow_div_factorial_le_exp D dp.le N)
    (exp_pos _).le) (by linarith [add_one_le_exp D] : 2 ≤ exp D) (by norm_num)
      (by positivity)).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right nl (by linarith : 0 ≤ G+2)]

theorem poly_bound {z : ι → ℂ} {j : ∀ i,Fin (q i) → Fin p × Fin p}
    (qs : ∀ i,q i ≤ 3) (bu : 1 ≤ B) (mass : ∑ i,‖z i‖ ≤ A)
    (cap : ∀ i s,|noiseSlot Y w (j i s).1 (j i s).2| ≤ B) :
    ‖polynomial Y z j w‖ ≤ A * B^3 := by
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass (by have := zero_lt_one.trans_le bu;positivity))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_mul,norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (prod_le_prod (fun _ _ => norm_nonneg _) (fun s _ => ?_)).trans
    (show (∏ _ : Fin (q i), B) ≤ B^3 by simpa using pow_le_pow_right₀ bu (qs i))
  simpa using cap i s

theorem partial_bound {x : ℂ} (ap : 0 ≤ A) (hp : 0 ≤ H) (xb : ‖x‖ ≤ A*exp H) :
    ‖expPartial N x‖ ≤ exp (H*N + A) := by
  rw [exp_add]
  refine (norm_sum_le ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg ap N) (exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro l hl
  rw [norm_div,Complex.norm_natCast,norm_pow,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (pow_le_pow_left₀ (norm_nonneg _) xb l).trans ?_
  rw [mul_pow,mul_comm,←exp_nat_mul,mul_comm H]
  exact mul_le_mul_of_nonneg_right
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hl).le) hp))
    (by positivity)

end HD44.Six.MarkLF
