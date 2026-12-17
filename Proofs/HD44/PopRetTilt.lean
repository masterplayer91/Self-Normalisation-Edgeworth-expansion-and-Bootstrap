import HD44.PopRetCondition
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


theorem cond_tilt_comm (me : MeasurableSet E) (hp : Q E ≠ 0)
    (ig : Integrable (fun x => exp (g x)) Q) :
    (ProbabilityTheory.cond Q E).tilted g = ProbabilityTheory.cond (Q.tilted g) E := by
  have a := integral_exp_pos ig
  have s : 0 < Q.real E := ENNReal.toReal_pos hp (measure_ne_top Q E)
  haveI : IsProbabilityMeasure (ProbabilityTheory.cond Q E) := cond_isProbabilityMeasure hp
  have z : 0 < ∫ x in E, exp (g x) ∂Q := by
    haveI : NeZero (Q.restrict E) := ⟨by
      intro h
      apply hp
      simpa using congrArg (fun m : Measure Ω => m Set.univ) h⟩
    exact integral_exp_pos ig.integrableOn
  ext A ma
  rw [ProbabilityTheory.cond_apply me,tilted_apply_eq_ofReal_integral g E,
    tilted_apply_eq_ofReal_integral g (E ∩ A),tilted_apply_eq_ofReal_integral g A,
    integral_div,integral_div,integral_div]
  rw [ProbabilityTheory.cond,Measure.restrict_smul,integral_smul_measure,
    integral_smul_measure,Measure.restrict_restrict ma,Set.inter_comm A E, ENNReal.toReal_inv,
    smul_eq_mul,smul_eq_mul]
  rw [← ENNReal.ofReal_inv_of_pos (by positivity),← ENNReal.ofReal_mul (by positivity)]
  rw [show (Q E).toReal = Q.real E by rfl]
  congr 1
  field_simp
  ring

theorem tilt_keep_loss (me : MeasurableSet E) (hp : Q E ≠ 0)
    (ig : Integrable (fun x => exp (g x)) Q)
    (gm : Measurable g) (cap : ∀ x ∈ E, |g x| ≤ L) (ln : 0 ≤ L) (mf : Measurable f) :
    1 - ‖phi (ProbabilityTheory.cond Q E) f‖^2 ≤
      exp (2*L)^2 * (1 - ‖phi (ProbabilityTheory.cond (Q.tilted g) E) f‖^2) := by
  let h := E.indicator g
  have hm : Measurable h := gm.indicator me
  have hb : ∀ x, |h x| ≤ L := by
    intro x
    by_cases hx : x ∈ E
    · simpa only [h,Set.indicator_of_mem hx] using cap x hx
    · simp [h,hx,ln]
  have e : (keep Q E hp : Measure Ω).tilted h = ProbabilityTheory.cond (Q.tilted g) E := by
    rw [←cond_tilt_comm me hp ig]
    apply tilted_congr
    filter_upwards [ae_cond_mem (μ:=Q) me] with x hx
    exact Set.indicator_of_mem hx g
  rw [←e]
  exact tilt_loss (keep Q E hp) hm hb mf

end Osc.Retain
end HD44.Six
