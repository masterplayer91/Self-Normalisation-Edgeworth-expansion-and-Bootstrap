import SelfNormalized.Section839TailFouTarget
import SelfNormalized.Section839TailFouAlgebra
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)


def empiricalCore (a:Fin k→ℂ) (t:ℝ) (J:Fin k→Fin p) (x:Rows n p):=
  Complex.exp (correction a t + ∑i,core (zRow a J x i) (dRow a t J x i))

theorem exact_core [NeZero n] (a:Fin k→ℂ) (R:Table k):
    empiricalCore a t J x = Complex.exp ((correction a t + quad a t R)+
      (quad a t (raw J x-R)-quad a t (outer (av J x)))):=by
  unfold empiricalCore
  rw [sum_core,qsub]
  congr 1
  ring

theorem compare_core [NeZero n] (a:Fin k→ℂ) (R:Table k) {W L:ℝ}
    (bound:tangentRadius a t ≤ W) (ge:‖empiricalCore a t J x‖≤L)
    (gp:‖gaussian a t R‖≤L):
    ‖empiricalCore a t J x-gaussian a t R*(1+quad a t (raw J x-R))‖ ≤
      L*(16*(W^4*total (raw J x-R)+W^2*energy (av J x))):=by
  rw [exact_core J x t a R] at ge ⊢
  have ln:0≤L:=(norm_nonneg _).trans gp
  apply (second_order_shift _ _ _ gp ge).trans
  apply mul_le_mul_of_nonneg_left _ ln
  exact mul_le_mul_of_nonneg_left (add_le_add ((quad_sq a t _).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rad_pos a t) bound _) (total_nn _)))
    ((quad_outer a t _).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (rad_pos a t) bound _) (e_non _)))) (by norm_num)

theorem compare_transform [NeZero n] (a:Fin k→ℂ) {W L:ℝ}
    (wt:weightClass ν B) (bn:0≤B) (mm:Matches ν) (bound:tangentRadius a t ≤ W)
    (emp:phasePrice P F J x t r α a ν ≤ L)
    (gp:‖gaussian a t (pop J P)‖≤L):
    ‖trialCF P F J x t r α a ν-refitResponse P F J x t r α a ν‖ ≤
      L*(4*(bill P F J x t r α a B+width W (pop J P) J x)):=by
  let R:=pop J P
  let u:=quad a t (raw J x-R)
  let s:=skewSum a t J x+extra P F J x r α a ν
  let D:=W^4*total (raw J x-R)+W^2*energy (av J x)
  have ge:‖empiricalCore a t J x‖≤L:=(sample_phase_le P F J x t r α ν a).trans emp
  have he:=compare_core J x t a R bound ge gp
  have hu:‖u‖^2≤D:=(quad_sq a t _).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (rad_pos a t) bound 4) (total_nn _)).trans
      (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (e_non _))))
  obtain ⟨hw,hs⟩:=trial_estimate P F J x t r α a wt bn mm
  have hw':‖trialCF P F J x t r α a ν-empiricalCore a t J x*(1+s)‖ ≤
      L*bill P F J x t r α a B:=by
    rw [empiricalCore,Complex.exp_add,mul_assoc]
    exact hw.trans (mul_le_mul_of_nonneg_right emp (bill_nn ..))
  apply (insert_skew ge gp hw' hs he hu).trans
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by norm_num)) ((norm_nonneg _).trans gp)
  have h1:=fourth_nn k W
  have h2:=block_nn J x
  have h3:=total_nn (raw J x-R)
  change 16*(W^4*total (raw J x-R)+W^2*energy (av J x)) ≤ width W R J x
  unfold width
  linarith only [h3,mul_nonneg (div_nonneg h1 (Nat.cast_nonneg n)) h2]
end OrdinaryWildThreeHalves.EvenFit.One.Refit
