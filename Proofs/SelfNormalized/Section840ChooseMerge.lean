import SelfNormalized.Section840ChooseSelect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
set_option maxHeartbeats 4500000
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Control
open OrdinaryWildThreeHalves.AdaptiveSieve
open EvenFit.Signed (loss loss_bound)
variable {n p:ℕ}

/-- Combine the two Gaussian movement errors and the smoothing loss with the
padded atom weights, uniformly over the size of the selected intersection. -/
theorem combine_rates [NeZero n] [NeZero p] {F:Matrix (Fin p) (Fin p) ℝ} (J:Finset (Fin p))
    {m t u a b z W C s:ℝ} (zn:0≤z) (wo:1≤W) (co:1≤C) (mn:0≤m)
    (mp:m≤joint (padded F s) J) (tn:0≤t) (tu:t≤5*z^J.card*(rate n p)^2)
    (un:0≤u) (uu:u≤loss J.card (logSize n p)) :
    let μ:=20*(1+z)^J.card*hdRate n p*joint (padded F s) J
    (1/(p:ℝ))^J.card/n≤μ ∧ 4*t*m≤μ ∧
    (|a-b|≤24*t*m+u+(2*(C*W^J.card)*μ+u*(2*(C*W^J.card)*1)) →
      |a-b|≤200*C*hdRate n p*cover (padded F s) ((1+z)*W) J) := by
  intro μ
  have sq : (rate n p)^2 = hdRate n p := rate_squared
  have rn : 0 ≤ hdRate n p := sq ▸ sq_nonneg _
  have jn := mn.trans mp
  have one : 1 ≤ (1+z)^J.card := one_le_pow₀ (by linarith only [zn])
  have h₁ : hdRate n p*joint (padded F s) J ≤ (1+z)^J.card*hdRate n p*joint (padded F s) J :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_left rn one) jn
  have h₂ : 20*(hdRate n p*joint (padded F s) J) ≤ μ := by
    unfold μ
    linarith only [h₁]
  have tm : 4*t*m ≤ μ := by
    rw [sq] at tu
    have t' := tu.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zn (by linarith : z≤1+z) J.card)
        (by norm_num : (0:ℝ)≤5)) rn)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left t' (by norm_num : (0:ℝ)≤4)) mp mn
      ((mul_nonneg (by norm_num) tn).trans (mul_le_mul_of_nonneg_left t' (by norm_num)))).trans_eq ?_
    unfold μ
    ring
  refine ⟨?_,tm,?_⟩
  · have y : reserve J ≤ joint (padded F s) J :=
      (le_add_of_nonneg_left (show 0≤upperIntersection F J s from measureReal_nonneg)).trans
        (padded_joint F s J)
    have d : 1/(n:ℝ) ≤ hdRate n p :=
      div_le_div_of_nonneg_right (one_le_pow₀ (logSize_ge_one n p)) (Nat.cast_nonneg _)
    rw [div_eq_inv_mul,←one_div]
    refine (mul_le_mul d y (by unfold reserve; positivity) rn).trans ?_
    linarith only [h₂,mul_nonneg rn jn]
  · intro diff
    have f : (exp (logSize n p)^J.card)⁻¹ ≤ joint (padded F s) J := by
      rw [←exp_nat_mul,←exp_neg,show -((J.card:ℝ)*logSize n p) = -1*J.card*logSize n p by ring]
      exact padded_floor F s J
    have v := uu.trans (loss_bound n p J)
    rw [sq] at v
    have ub : 4*u ≤ μ := by
      have h := v.trans (mul_le_mul_of_nonneg_left f (by positivity))
      linarith only [h,h₂]
    have cw : 1 ≤ C*W^J.card := one_le_mul_of_one_le_of_one_le co (one_le_pow₀ wo)
    have μn : 0 ≤ μ := (mul_nonneg (by norm_num : (0:ℝ)≤4) un).trans ub
    have wu := mul_le_mul_of_nonneg_left ub (zero_le_one.trans cw)
    have wm := le_mul_of_one_le_left μn cw
    refine diff.trans (le_trans (b:=10*(C*W^J.card)*μ) ?_ (le_of_eq ?_))
    · linarith only [tm,ub,wm,wu,μn]
    · unfold cover μ
      rw [mul_pow]
      ring

#print axioms combine_rates
end OrdinaryWildThreeHalves.Calibration.Endpoints.Control
