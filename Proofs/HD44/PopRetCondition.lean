import HD44.DilatedPhase
import HD44.TiltLoss
import Mathlib.Probability.ConditionalProbability
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc.Retain
open Mill Window
open Wild45 (phi)
open scoped Classical
variable {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
  {E : Set Ω} {f g : Ω → ℝ}


def keep (Q : Measure Ω) [IsProbabilityMeasure Q] (E : Set Ω) (h : Q E ≠ 0) : ProbabilityMeasure Ω :=
  ⟨ProbabilityTheory.cond Q E,cond_isProbabilityMeasure h⟩

theorem cut_cost (me : MeasurableSet E) (hp : Q E ≠ 0) (mf : Measurable f) :
    1 - ‖phi Q f‖^2 ≤ 1 - ‖phi (ProbabilityTheory.cond Q E) f‖^2 + 4 * Q.real Eᶜ := by
  let R := ProbabilityTheory.cond Q E
  haveI : IsProbabilityMeasure R := cond_isProbabilityMeasure hp
  have mass : Q.real E + Q.real Eᶜ = 1 := by
    rw [measureReal_compl me,measureReal_univ_eq_one]
    ring
  have pos : 0 < Q.real E := ENNReal.toReal_pos hp (measure_ne_top Q E)
  have h : Q.real E • phi R f = ∫ x in E,wave (f x) ∂Q := by
    unfold phi R ProbabilityTheory.cond
    rw [integral_smul_measure, ENNReal.toReal_inv,←smul_assoc,smul_eq_mul]
    rw [show (Q E).toReal = Q.real E by rfl]
    rw [mul_inv_cancel₀ pos.ne',one_smul]
    rfl
  have e : ‖∫ x in Eᶜ,wave (f x) ∂Q‖ ≤ Q.real Eᶜ := by
    simpa only [one_mul] using norm_setIntegral_le_of_norm_le_const
      (μ:=Q) (f:=fun x => wave (f x)) (C:=1) (measure_lt_top Q Eᶜ)
        (fun x _ => (wave_norm _).le)
  have cmp : ‖phi R f‖ ≤ ‖phi Q f‖ + 2*Q.real Eᶜ := by
    have j : Q.real E * ‖phi R f‖ ≤ ‖phi Q f‖ + Q.real Eᶜ := by
      have sub : ∫ x in E,wave (f x) ∂Q = phi Q f - ∫ x in Eᶜ,wave (f x) ∂Q :=
        eq_sub_of_add_eq (integral_add_compl me (wave_int Q mf))
      have n := congrArg norm h
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos pos,sub] at n
      rw [n]
      exact (norm_sub_le ..).trans (add_le_add le_rfl e)
    linarith only [j,mul_le_mul_of_nonneg_left (char_le R f) (measureReal_nonneg (μ:=Q) (s:=Eᶜ)),
      congrArg (fun x => x*‖phi R f‖) mass]
  change _ ≤ 1 - ‖phi R f‖^2 + _
  linarith only [mul_le_mul_of_nonneg_right cmp (add_nonneg (norm_nonneg (phi R f))
     (norm_nonneg (phi Q f))),
    mul_le_mul_of_nonneg_left (add_le_add (char_le R f) (char_le Q f))
      (measureReal_nonneg (μ:=Q) (s:=Eᶜ))]

end Osc.Retain
end HD44.Six
