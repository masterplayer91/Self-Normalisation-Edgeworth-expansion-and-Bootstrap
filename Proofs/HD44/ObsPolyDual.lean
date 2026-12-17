import HD44.ObsPolyOrigin
import HD44.GJetDual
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

open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}


def mark (k : Fin p) (r : ℝ) (s : Slot p) :=
  r * ∑ i, if s.lab i = k then (1:ℝ) else 0

theorem mark_nn (k : Fin p) (rn : 0 ≤ r) (s : Slot p) : 0 ≤ mark k r s :=
  mul_nonneg rn (sum_nonneg fun _ _ => by split <;> norm_num)

theorem toll_mark (k : Fin p) (r : ℝ) (t : Quad p) :
    TrialPoly.toll (mark k r) t = 1 + r*countLab t k := by
  simp only [TrialPoly.toll,mark,countLab,←mul_sum]

def MarkedCost (P : RowLaw p) (n : ℕ) (q a η T : ℝ) (ω : Weights p C)
    (j : Fin p) (H : ℝ) (x : Slot p → ℝ) :=
  ∀ k : Fin p,∀ r : ℝ, ∀ rn : 0 ≤ r,
    r*(ω.w k + if k=j then 1 else 0) ≤ 1 →
      q * unshiftedCost P n q a η T j x 4 (mark k r) (mark_nn k rn) ≤ H

def OriginCost (P : RowLaw p) (n : ℕ) (q a η T A : ℝ) :=
  ∀ j,∀ k : ℕ,1 ≤ k → k ≤ 3 →
    √(Dsize n p) * unshiftedCost P n q a η T j 0 k (fun _ => 0) (fun _ => le_rfl) ≤ A

def LineCost (P : RowLaw p) (n : ℕ) (M q a η T δ : ℝ) (ω : Weights p C) (H : ℝ) :=
  ∀ Y : Rows n p, good P M 1 δ ω Y → ∀ j,∀ v ∈ unitSeg,
    MarkedCost P n q a η T ω j H (v • centered P Y)

theorem marked_fourth [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀))
    (hc : MarkedCost P n q a η T ω j H x₀) :
    FourthAt ω j q H (movingFace P n q a j) x₀ := by
  let f := movingFace P n q a j
  have qp := h.gate.qp
  have hn : ∀ t,0 ≤ fourthEntry q f x₀ t := fun _ => mul_nonneg qp.le (abs_nonneg _)
  have test (k : Fin p) (r : ℝ) (rn : 0 ≤ r)
      (small : r*(ω.w k + if k=j then 1 else 0) ≤ 1) :
      ∑ t,(1+r*countLab t k)*fourthEntry q f x₀ t ≤ H := by
    have b := price_bound eq h h' j (by decide : 1 ≤ 4) (mark k r) (mark_nn k rn)
    have e := (mul_le_mul_of_nonneg_left b qp.le).trans (hc k r rn small)
    rw [mul_sum] at e
    simp_rw [toll_mark] at e
    exact le_trans (le_of_eq (sum_congr rfl fun t _ => mul_left_comm _ _ _)) e
  have mass : ∑ t,fourthEntry q f x₀ t ≤ H := by
    simpa using test j 0 le_rfl (by simp)
  refine ⟨mass,fun k => dual_scalar ?_ ((sum_nonneg fun t _ => hn t).trans mass) ?_⟩
  · exact add_nonneg (ω.nn _) (by split <;> norm_num)
  intro r rn small
  apply le_trans _ (test k r rn small)
  rw [mul_sum]
  apply sum_le_sum
  intro t _
  rw [mul_left_comm,mul_comm (fourthEntry _ _ _ _)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hn _)

theorem origin_mass [NeZero m] (eq : scatter P n 0 = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a 0))
    (hc : OriginCost P n q a η T A) : JetMass P n q a A := by
  intro j k lo hi
  have b := price_bound eq h h' j lo (fun _ => 0) (fun _ => le_rfl)
  simp only [TrialPoly.toll,sum_const_zero,add_zero,one_mul] at b
  exact (mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)).trans (hc j k lo hi)

end Observed
end Cubic
end Osc
end HD44.Six
