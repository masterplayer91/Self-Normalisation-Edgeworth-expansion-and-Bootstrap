import HD44.ObsPolyHits
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open Counts
open Winner (dot freq likelihood translated_mass)
variable {Hmat : Counts.Mat p}
theorem hit_cost_of_chart (mn : 0 ≤ M) (kp : 0 < κ) (law : Laws P M κ K b ρ)
    (fac : Factor P Hmat) (loc : Location n p q T) (cl : withinChart P n M (gram D))
    (r : Regime n p M κ) (qu : q ≤ u)
    (ne : I.Nonempty) (bound : I.card ≤ order n p) :
    (exp 4)^I.card * hits D u I ≤
      blockPrice 0 T κ * cover (table Hmat q) (Counts.SparseRank.base M T κ) I := by
  obtain ⟨sys⟩ := system_exists kp law fac ne (chart mn r cl bound) r.patchable
  have cv (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      (sys.G * sys.G.transpose) i j = gram D i j / n := by
    rw [sys.cov]; exact if_pos ⟨hi,hj⟩
  have h := one_block kp law fac loc ne (exp_nonneg 4) sys (fun _ => atMargin n D u)
    (fun _ j _ => margin_lower law.std cl r loc qu j) 0
  refine (mul_le_mul_of_nonneg_left (hits_le (safe_of_chart law.std r cl) u cv) (by positivity)).trans ?_
  simpa [labelsOf,mixed,Counts.SparseRank.base,mul_sum] using h

theorem last_cost_of_chart (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K) (law : Laws P M κ K b ρ)
    (loc : Location n p q T) (cl : withinChart P n M (gram D)) (r : Regime n p M κ)
    (qu : q ≤ u) : layer (hits D u) univ (order n p) ≤ fee M K T κ * goalRate n p := by
  obtain ⟨Hmat,fac⟩ := factor_exists kp.le law.spec
  have hn := block_price_nn (m:=0) (T:=T) kp
  have bound : (exp 4)^(order n p) * layer (hits D u) univ (order n p) ≤ fee M K T κ := by
    unfold layer fee
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (generating_bound ku law fac loc le_rfl base_nn) hn)
    rw [←cover_sum,mul_sum,mul_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.powersetCard (order n p)))
      (fun J _ _ => mul_nonneg hn (cover_nn (table_nn _ _) base_nn J)))
    apply sum_le_sum
    intro J hJ
    have hj := (mem_powersetCard.mp hJ).2
    have ne := Finset.card_pos.mp (r.pos.trans_eq hj.symm)
    simpa only [hj] using hit_cost_of_chart mn kp law fac loc cl r qu ne hj.le
  apply le_of_mul_le_mul_left _ (pow_pos (exp_pos 4) (order n p))
  refine bound.trans ?_
  rw [mul_comm ((exp 4) ^ _),mul_assoc]
  exact le_mul_of_one_le_right (Counts.SparseRank.fee_nn kp) order_rate


theorem error_of_chart [NeZero m] (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (cl : withinChart P n M (gram D)) (r : Regime n p M κ) (qu : q ≤ u) :
    |cubeRank D u - cdfAt n D u| ≤ fee M K T κ * goalRate n p :=
  (bonferroni (safe_of_chart law.std r cl) u r.pos).trans
    (last_cost_of_chart mn kp ku law loc cl r qu)


end Observed
end Cubic
end Osc
end HD44.Six
