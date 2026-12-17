import HD44.ObsPolyWidth
import HD44.GJetLevel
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


section
open Tilt.Jet

def fixedCost (n : ℕ) [NeZero n] (D : Rows m p) (q a η T : ℝ) (I : Finset (Fin p)) :=
  4*(atLevel n D q a η T (mu n p) (fun _ => 0) (fun _ => le_rfl) (lane4 p) (direct D I)/24) +
    atLevel n D q a η T (mu n p) (fun _ => 0) (fun _ => le_rfl) (lane6 p) (direct D I)/144

def totalCost (n : ℕ) [NeZero n] (D : Rows m p) (q a η T : ℝ) :=
  ∑ k ∈ Finset.range (order n p+1),∑ I ∈ univ.powersetCard k,fixedCost n D q a η T I

theorem cost_contraction {ι : Type} [Fintype ι] [Nonempty ι] (c w : ι → ℝ) (s : ℝ)
    (bound : ∀ t, |w t| ≤ A) (mass : ∑ t,|c t / s| ≤ B) :
    |∑ t,c t * (w t/s)| ≤ B*A := by
  have an : 0 ≤ A := (abs_nonneg _).trans (bound (Classical.arbitrary ι))
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right mass an)
  rw [sum_mul]
  apply sum_le_sum
  intro t _
  rw [show c t * (w t/s) = c t / s * w t by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)

theorem fixed_bound [NeZero m] (reg : Correction.Regular P M Y)
    (mom : Sixth (P:Measure (Vec p)) M) (hv : v ∈ unitSeg)
    (eq : scatter P n (v • centered P Y) = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) :
    |fourSheet P n q a (v • centered P Y) I + pairedSheet P n q a (v • centered P Y) I| ≤
      fixedCost n D q a η T I * widthGram n p M 4 := by
  have u := bound4 h hi (J:=fun _ => 0) (fun _ => le_rfl) (s:=mu n p)
  have w := bound33 h hi (J:=fun _ => 0) (fun _ => le_rfl) (s:=mu n p)
  simp only [Jet.price,sum_const_zero,add_zero,one_mul] at u w
  have u' := cost_contraction (coef4 n D q a I) _ _ (coord4_bound reg mom hv) u
  have w' := cost_contraction (coef33 n D q a I) _ _ (coord33_bound reg mom hv) w
  simp only [fourSheet,pairedSheet,truncateAt,hi,if_true,eq,co4,co33,response_gram]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (add_le_add u' (mul_le_mul_of_nonneg_left w' (by norm_num : (0:ℝ)≤1/2))).trans_eq
    (by unfold fixedCost;ring)

theorem correction_bound [NeZero m] (reg : Correction.Regular P M Y)
    (mom : Sixth (P:Measure (Vec p)) M) (hv : v ∈ unitSeg)
    (eq : scatter P n (v • centered P Y) = gram D) (h : Central n D q η T a) :
    |correctionAt P n q a (v • centered P Y)| ≤ totalCost n D q a η T * widthGram n p M 4 := by
  rw [correctionAt,←tally_add]
  unfold totalCost tally partialSum layer
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro I hi
  exact fixed_bound reg mom hv eq h ((mem_powersetCard.mp hi).2.le.trans
    (Nat.le_of_lt_succ (mem_range.mp hk)))

end

end Observed
end Cubic
end Osc
end HD44.Six
