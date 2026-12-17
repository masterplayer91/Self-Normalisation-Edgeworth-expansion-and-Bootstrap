import HD44.ReplaceCov
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Perturb
open Mill Window
open Wild45 (setAt setAt_meas)
variable {E : Type*} [MeasurableSpace E]
    {Q : Fin n → ProbabilityMeasure E} {f : Fin n → E → ℂ} {g : (Fin n → E) → ℂ}
    {S : Finset (Fin n)}

theorem retained (dn : 0 ≤ d) (du : d ≤ 1) : exp (-d) ≤ 1-d/2 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp d) (show 0 ≤ 1-d/2 by linarith)]

theorem accumulate (Q : Fin n → ProbabilityMeasure E)
    (fm : ∀ i,Measurable (f i)) (fu : ∀ i y,‖f i y‖ ≤ 1)
    (gm : Measurable g) (gu : ∀ x,‖g x‖ ≤ 1)
    (z : E) (loss : Fin n → ℝ) (hn : 0 ≤ H) (range : ∀ i, 0 ≤ loss i ∧ loss i ≤ 1)
    (dec : ∀ i, ‖expect Q f i‖ ≤ exp (-(loss i)))
    (pert : ∀ i, ∃ w : (Fin n → E) → ℝ, Integrable w (indRows Q) ∧
      (∀ x, ‖f i (x i) - expect Q f i‖ * ‖g x - g (setAt i x z)‖ ≤ w x) ∧
      (∫ x,w x ∂indRows Q) ≤ H * loss i / 2)
    (S : Finset (Fin n)) :
    ‖∫ x,(∏ l ∈ S,f l (x l))*g x ∂indRows Q‖ ≤ exp (-(∑ i ∈ S,loss i)) + H := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [prod_empty,one_mul,sum_empty,neg_zero,exp_zero]
    exact (norm_integral_le_of_norm_le_const (μ:=indRows Q) (ae_of_all _ gu)).trans
      (by simp [hn])
  | @insert i S hi ih =>
    obtain ⟨w,wi,cap,pr⟩ := pert i
    have e := replace Q fm fu gm gu i z S hi wi cap
    refine (e.trans (add_le_add
      (mul_le_mul (dec i) ih (norm_nonneg _) (exp_pos _).le) pr)).trans ?_
    rw [sum_insert hi,neg_add,exp_add,mul_add]
    linarith only [mul_le_mul_of_nonneg_right (retained (range i).1 (range i).2) hn]

theorem osc_center {ν : Measure E} [IsProbabilityMeasure ν]
    {h : E → ℝ} (m : Measurable h) {b : E → ℝ}
    (bi : Integrable b ν) (v : ∀ y, |h y| ≤ b y)
    (ub : (∫ z,b z ∂ν) ≤ A) (y : E) :
    ‖wave (h y) - Wild45.phi ν h‖ ≤ 2*(b y+A) := by
  have p : ‖wave 0 - Wild45.phi ν h‖ ≤ 2*A := by
    have e : wave 0 = ∫ _ : E,wave 0 ∂ν := by simp
    rw [e]
    change ‖_ - ∫ z,wave (h z) ∂ν‖ ≤ _
    rw [←integral_sub (integrable_const _) (Osc.wave_int ν m)]
    apply (norm_integral_le_of_norm_le (bi.const_mul 2) (ae_of_all _ ?_)).trans
    · rw [integral_const_mul];linarith
    intro z
    apply (Osc.wave_diff _ _).trans
    rw [zero_sub,abs_neg]
    linarith only [v z]
  have hv := Osc.wave_diff (h y) 0
  rw [sub_zero] at hv
  rw [←sub_add_sub_cancel (wave (h y)) (wave 0) (Wild45.phi ν h)]
  exact (norm_add_le _ _).trans (by linarith only [hv,p,v y])
end Perturb
end HD44.Six
