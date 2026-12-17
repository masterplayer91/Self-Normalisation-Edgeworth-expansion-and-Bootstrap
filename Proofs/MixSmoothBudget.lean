import MixSmoothMass
import MixSplitInject
import MixR28Ratio
noncomputable section
namespace SelfNormalized.FixedEndpoint.Mixed
open Specification Experiments RowCoefficient CutProjection ShiftedInversion MeasureTheory Real Filter Finset OperatorCylinder
open scoped BigOperators Topology
variable {p k n m s : ℕ} {q M b ρ L σ ε K : ℝ}
set_option maxHeartbeats 900000

theorem noise_markov (k : ℕ) {T : ℝ} (tp : 0 < T) :
    (freq k).real {z | T ≤ ‖z‖} ≤ (∫ z, ‖z‖ ∂freq k)*T⁻¹ := by
  have int : Integrable (fun z => ‖z‖) (freq k) := by simpa using Smooth.freq_power k 1
  rw [← div_eq_mul_inv, le_div_iff₀ tp,mul_comm]
  exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun z => norm_nonneg z) int T

theorem noise_budget (s : ℕ) (np : 0 < n) {H K : ℝ} (hp : 0 ≤ H) (kp : 0 ≤ K) :
    let σ := (n:ℝ)^(-((6*s+4:ℕ):ℝ))
    let T := (n:ℝ)^(3*s)
    σ*T ≤ 1 ∧
    σ*T + ((n:ℝ)*H)*(K*(σ*T)) ≤ (1+H*K)*T⁻¹ ∧
    T⁻¹ ≤ (stepSize n)^(3*s) := by
  intro σ T
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast np
  have nr := zero_lt_one.trans_le n1
  have sp : 0 < σ := Real.rpow_pos_of_pos nr _
  have t1 : 1 ≤ T := one_le_pow₀ n1
  have tp := zero_lt_one.trans_le t1
  have aux : (n:ℝ)*(σ*T) ≤ T⁻¹ := by
    rw [← one_div,le_div_iff₀ tp]
    calc
      _ = σ*(n:ℝ)^(1+3*s+3*s) := by unfold T; rw [pow_add,pow_add,pow_one]; ring
      _ ≤ σ*(n:ℝ)^(6*s+4) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ n1 (by omega)) sp.le
      _ = 1 := by unfold σ; rw [Real.rpow_neg nr.le,Real.rpow_natCast,inv_mul_cancel₀ (by positivity)]
  have sm : σ*T ≤ T⁻¹ := (le_mul_of_one_le_left (by positivity) n1).trans aux
  refine ⟨sm.trans (inv_le_one_of_one_le₀ t1),?_,?_⟩
  · rw [add_mul,one_mul,show (n:ℝ)*H*(K*(σ*T))=H*K*((n:ℝ)*(σ*T)) by ring]
    exact add_le_add sm (mul_le_mul_of_nonneg_left aux (by positivity))
  · have sn : √(n:ℝ) ≤ n := (Real.sqrt_le_iff.mpr ⟨nr.le,by nlinarith⟩)
    unfold T stepSize
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) sn) _

end SelfNormalized.FixedEndpoint.Mixed
#print axioms SelfNormalized.FixedEndpoint.Mixed.noise_budget
