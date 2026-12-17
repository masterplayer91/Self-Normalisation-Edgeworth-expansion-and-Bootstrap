import HD44.AcceptCount
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Accept
open Mill Window
open Wild45 (phi)
variable {E : Type*} [MeasurableSpace E] {μ : Measure E} [IsProbabilityMeasure μ]
    {Q : Fin n → ProbabilityMeasure E} {G : Fin n → Set E} {S : Finset (Fin n)}
open scoped Classical

theorem average (m : ∀ i,MeasurableSet (G i)) (dn : 0 ≤ d) (du : d ≤ 1)
    (pr : ∀ i ∈ S, 1/2 ≤ (Q i:Measure E).real (G i))
    {H : (Fin n → E) → ℝ} (hm : Measurable H)
    {B : Set (Fin n → E)} (mb : MeasurableSet B)
    (cond : ∀ x ∉ B, ‖phi (indRows Q) (fun y => H (mix G x y))‖ ≤
      exp (C-d*(active G x).card)) :
    ‖phi (indRows Q) H‖ ≤ (indRows Q).real B + exp (C-d/4*S.card) := by
  let ν := indRows Q
  let U := fun z : (Fin n → E) × (Fin n → E) => mix G z.1 z.2
  have mp : MeasurePreserving U (ν.prod ν) ν := mix_mp Q m
  have intH := Osc.wave_int (ν.prod ν) (hm.comp mp.measurable)
  have e : phi ν H = ∫ x, phi ν (fun y => H (mix G x y)) ∂ν := by
    have mw : Measurable (fun x => wave (H x)) := by unfold wave;fun_prop
    have z := integral_map (μ:=ν.prod ν) mp.measurable.aemeasurable mw.aestronglyMeasurable
    rw [mp.map_eq] at z
    exact z.trans (integral_prod _ intH)
  have ib : Integrable (B.indicator (fun _ => (1:ℝ))) ν :=
    (integrable_const _).indicator mb
  have ie := (((bd_total (charge_bd m d)).ex).int ν).const_mul (exp C)
  change ‖phi ν H‖ ≤ _
  rw [e]
  apply (norm_integral_le_of_norm_le (ib.add ie) (ae_of_all _ ?_)).trans
  · rw [integral_add' ib ie,integral_indicator mb,setIntegral_const,
      smul_eq_mul,mul_one,integral_const_mul,sub_eq_add_neg,exp_add]
    apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rw [show -(d/4*(S.card:ℝ)) = -d/4*S.card by ring]
    exact count_cost m dn du pr
  intro x
  simp only [Pi.add_apply]
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx]
    exact (char_le _ _).trans (le_add_of_nonneg_right (by positivity))
  rw [Set.indicator_of_not_mem hx,zero_add,active_exp,←exp_add]
  simpa only [neg_mul,sub_eq_add_neg] using cond x hx
end Accept
end HD44.Six
