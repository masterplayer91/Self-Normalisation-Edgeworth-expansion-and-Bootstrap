import HD44.XHStats
import HD44.XRNormalize
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}

variable {e D r k T Z b c d : ℝ}

theorem amp (ep : 0 < e) (kp : 1 ≤ k)
    (kl : k ≤ 2*(-log e)) (ke : k^3 * e ≤ 1) :
    exp (k/4)*k*e ≤ 1 := by
  have kp' := zero_lt_one.trans_le kp
  have e₁ : exp (k/4)^2 * e ≤ 1 := by
    rw [←exp_nat_mul,←show exp (log e) = e from exp_log ep,←exp_add,exp_le_one_iff]
    push_cast
    linarith only [kl]
  have e₂ := (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ kp (by decide : 2 ≤ 3)) ep.le).trans ke
  apply le_of_sq_le_sq _ zero_le_one
  refine le_trans (le_of_eq (show (exp (k / 4) * k * e)^2 =
    (exp (k/4)^2*e)*(k^2*e) by ring)) ?_
  rw [one_pow]
  exact mul_le_one₀ e₁ (by positivity) e₂

theorem sum_price (ep : 0 < e) (eu : e ≤ 1) (kp : 1 ≤ k) (dp : 1 ≤ D) (rp : 1 ≤ r)
    (hp : 1 ≤ H) (tp : 1 ≤ T) (ke : k^3 * e ≤ 1) (room : r ≤ H*(k*D))
    (h₁ : b ≤ T*k*r*e) (h₂ : c ≤ T*r^2*e^2/D)
    (h₃ : d ≤ T*r^3*e^4/D^3) :
    let X := T*k*r*e
    b ≤ X ∧ c ≤ X^2 ∧ d ≤ X^4 ∧
    b+c+d ≤ (1+H+H^2)*X := by
  have kn := zero_lt_one.trans_le kp
  have dn := zero_lt_one.trans_le dp
  have rn := zero_lt_one.trans_le rp
  have hn := zero_lt_one.trans_le hp
  have tn := zero_lt_one.trans_le tp
  intro X
  have a : c ≤ X^2 := by
    refine (h₂.trans (div_le_self (by positivity) dp)).trans ?_
    have kg : T ≤ (T*k)^2 :=
      (le_mul_of_one_le_right tn.le kp).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le tp kp) (by decide))
    unfold X
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right kg (by positivity)) (by positivity)
  have z : d ≤ X^4 := by
    refine (h₃.trans (div_le_self (by positivity) (one_le_pow₀ dp))).trans ?_
    have kg : T ≤ (T*k)^4 :=
      (le_mul_of_one_le_right tn.le kp).trans (le_self_pow₀ (one_le_mul_of_one_le_of_one_le tp kp) (by decide))
    unfold X
    rw [mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul kg (pow_le_pow_right₀ rp (by decide)) (by positivity) (by positivity)) (by positivity)
  have c₁ : c ≤ H*X := by
    apply h₂.trans
    apply (div_le_iff₀ dn).mpr
    unfold X
    linarith only [mul_le_mul_of_nonneg_left (mul_le_of_le_one_right rn.le eu |>.trans room)
      (show 0 ≤ T*r*e by positivity)]
  have kn' : k*e^3 ≤ 1 := by
    have z : k*e ≤ 1 := (mul_le_mul_of_nonneg_right
      (le_self_pow₀ kp (by decide : 3 ≠ 0)) ep.le).trans ke
    exact (mul_le_mul_of_nonneg_left (pow_le_of_le_one ep.le eu (by decide : 3 ≠ (0:ℕ))) kn.le).trans z
  have d₁ : d ≤ H^2*X := by
    apply h₃.trans
    apply (div_le_iff₀ (by positivity : 0 < D^3)).mpr
    have z := mul_le_mul (pow_le_pow_left₀ rn.le room 2) (kn'.trans dp)
      (show 0 ≤ k*e^3 by positivity) (by positivity)
    have a := mul_le_mul_of_nonneg_left z (show 0 ≤ T*r*e by positivity)
    unfold X
    exact le_of_mul_le_mul_left (by linarith only [a]) kn
  change b ≤ X at h₁
  exact ⟨h₁,a,z,by linarith only [h₁,c₁,d₁]⟩

end High
end HD44.Six.Counts.SparseRank.Pop
