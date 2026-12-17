import SelfNormalized.Section833Mark
import SelfNormalized.Section833TiltBase
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration
variable {ι α : Type*} [Fintype ι] [MeasurableSpace α] {μ : Measure α}
variable {M D d K : ℝ} {n : ℕ}
set_option maxHeartbeats 1500000


open Base
variable {P : ProbabilityMeasure α} {L a : ℝ} {f v : α → ℝ}

/-- Mean-square control for a general centered row feature, on a complete
block under an actual exponential tilt. Zero tilt covers the ordinary law. -/
theorem tilted_second [NeZero n]
    (s : HasScore (P : Measure α) f K)
    (vm : Measurable v) (v₂ : Integrable (fun x => v x^2) (P : Measure α))
    (vb : (∫ x, v x^2 ∂(P : Measure α)) ≤ 1)
    (cap : ∀ x, |a*v x| ≤ L) :
    let Q := rowTilt P (fun x => a*v x) (measurable_const.mul vm) cap
    let g := fun x : Fin n → α => (∑ i, f (x i))/(n:ℝ)
    Integrable (fun x => g x ^ 2) (sample Q n) ∧
      (∫ x, g x ^ 2 ∂sample Q n) ≤
        2*(exp (2*L)*K/(n:ℝ)) + 2*(exp (2*L)*|a| * ((K+1)/2))^2 := by
  intro Q g
  let m := ∫ y, f y ∂(Q : Measure α)
  let V (x : Fin n → α) := (∑ i, (f (x i) - m))/(n:ℝ)
  have n0 : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have drift := finite_second_tilt_drift P f v s.meas vm s.second v₂ cap s.zero
  have db : |m| ≤ exp (2*L)*|a| * ((K+1)/2) :=
    drift.trans (mul_le_mul_of_nonneg_left (by linarith only [s.est,vb]) (by positivity))
  have t : Integrable (fun x => f x ^ 2) (Q:Measure α) :=
    integrable_row_tilt P (measurable_const.mul vm) cap s.second
  have j : (∫ x, f x ^ 2 ∂(Q : Measure α)) ≤ exp (2*L)*K :=
    (tilted_expectation_bound P (measurable_const.mul vm) cap s.second
      (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left s.est (exp_nonneg _))
  obtain ⟨i,z⟩ := iid_block_fluctuation_sq Q (univ : Finset (Fin n)) f s.meas t
  have var : (∫ x, V x ^ 2 ∂sample Q n) ≤ exp (2*L)*K/n := by
    rw [card_univ,Fintype.card_fin] at z
    refine z.trans ((div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left j n0.le) (sq_nonneg _)).trans_eq ?_)
    field_simp
    ring
  have eq (x : Fin n → α) : V x = g x - m := by
    unfold V g
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      sub_div,mul_div_cancel_left₀ _ n0.ne']
  have gm : Measurable g :=
    (Finset.measurable_sum _ (fun i _ => s.meas.comp (measurable_pi_apply i))).div_const _
  have b (x) : g x ^ 2 ≤ 2*V x ^ 2 + 2*m^2 := by
    rw [eq];linarith only [sq_nonneg (g x-2*m)]
  have vi : Integrable (fun x => V x ^ 2) (sample Q n) := i
  have bi : Integrable (fun x => 2*V x ^ 2 + 2*m^2) (sample Q n) :=
    (vi.const_mul _).add (integrable_const _)
  have gi : Integrable (fun x => g x ^ 2) (sample Q n) := by
    refine bi.mono' (gm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact b x
  refine ⟨gi,(integral_mono gi bi b).trans ?_⟩
  rw [integral_add (vi.const_mul _) (integrable_const _),integral_const_mul,
    integral_const,measureReal_univ_eq_one,one_smul]
  have d2 := pow_le_pow_left₀ (abs_nonneg m) db 2
  rw [sq_abs] at d2
  linarith only [var,d2]

#print axioms tilted_second

end OrdinaryWildThreeHalves.Calibration
