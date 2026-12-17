import HD44.XFPair
import HD44.XFGap
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}

open Correction Osc.Cubic.Observed
open Uniform.Cubic (cutoff_log small_order scale_sq signDir pair outside)
variable {U : ℝ}
variable {d : Vec p} {F : Fin p → Osc.Cubic p} {v : I → ℝ}

variable [Fintype ι]
theorem sum_pop (n : ℕ) [NeZero n] (θ : Vec p) (X : Rows n p) :
    (∑ j, θ j * popLinear n p j X) = sumScore n θ X := by
  simp only [popLinear,sumScore,Retain.score,←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  rw [sum_comm]
  rfl

theorem wave_bd (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p) :
    Bdd (rawWave P n θ d) := by
  unfold rawWave Uniform.Cubic.pair
  simp_rw [sum_pop]
  exact ((cast_bdd (sumScore_bdd n θ)).add
    ((cast_bdd (sumScore_bdd n d)).mul (Bdd.const Complex.I))).ex

theorem centered_bd (P : RowLaw p) (n : ℕ) [NeZero n] (j : Slot p) :
    BD (fun X : Rows n p => centered P X j) := by
  simp_rw [←sum_slot]
  exact BD.sum univ (fun i => (bd_slot P n j).comp (measurable_pi_apply i))

theorem tensor (P : RowLaw p) (n : ℕ) [NeZero n] (θ d : Vec p)
    (r : ι → Slot p) (a : ι → ℂ) :
    (∫ X,rawWave P n θ d X * Complex.exp (∑ j,a j*(centered P X (r j):ℂ))
      ∂sample P n) =
      (∫ x, Complex.exp ((Retain.score n d x : ℂ)*Complex.I) *
      Complex.exp ((Retain.score n θ x:ℂ) + ∑ i, a i * (centeredSlot P n (r i) x:ℂ))
        ∂(P:Measure (Vec p)))^n := by
  let F := fun x => Complex.exp ((Retain.score n d x : ℂ)*Complex.I) *
    Complex.exp ((Retain.score n θ x:ℂ) + ∑ i, a i * (centeredSlot P n (r i) x:ℂ))
  let ms : ∀ _ : Fin n, MeasureSpace (Vec p) := fun _ => ⟨(P:Measure (Vec p))⟩
  have fact := @integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _ => Vec p)
    (fun _ => F) ms (fun _ => inferInstanceAs (SigmaFinite (P:Measure (Vec p))))
  change (∫ X, ∏ i, F (X i) ∂sample P n) = ∏ _i : Fin n, (∫ x, F x ∂(P:Measure (Vec p))) at fact
  rw [prod_const,card_univ,Fintype.card_fin] at fact
  refine Eq.trans ?_ fact
  apply integral_congr_ae
  filter_upwards with X
  simp only [F,rawWave,Uniform.Cubic.pair,sum_pop,sumScore,←sum_slot,Complex.ofReal_sum,
    ←Complex.exp_add,←Complex.exp_sum,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [sum_comm (f:=fun j i => a j*(centeredSlot P n (r j) (X i):ℂ))]
  congr 1
  ring

end Annulus
end HD44.Six.Counts.SparseRank.Pop
