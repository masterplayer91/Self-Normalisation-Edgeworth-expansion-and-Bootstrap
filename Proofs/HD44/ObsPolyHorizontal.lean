import HD44.ObsPolyReduction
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

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}


/-- The origin estimate takes one tangential derivative before any
triangle inequality. A pure vertical derivative on its own would lose
the required scaling when q is much smaller than the square root of D. -/
def horizontalCost (P : RowLaw p) (n : ℕ) (q a η T : ℝ) (j : Fin p)
    (x : Slot p → ℝ) (k : ℕ) :=
  let z := graphAt P n q a x
  let d := TrialPoly.frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  let g := vertFace P n j
  let c := d.cost z k true R
  ∑ i,Jet.Frame.loss (Winner.inverseCost η T) c k *
    d.cost z k true (tangent R (d.axis i).1 g)

theorem horizontal_bound [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀)) (j : Fin p) (k : ℕ) :
    (∑ t,|entryD (movingFace P n q a j) x₀ (k+1) t|) ≤
      horizontalCost P n q a η T j x₀ k := by
  let z := graphAt P n q a x₀
  let d := TrialPoly.frame q (fun _ : Slot p => 0) (fun _ => le_rfl)
  let R := residual P n q a
  let g := vertFace P n j
  have cg : ContDiffAt ℝ ∞ g z := vert_smooth eq h.gate.safeX j _
  have sm := smooth_level eq h h'
  have b : q < shiftedLevel P n q a x₀ := by rw [level_exact eq];exact h'.interior
  have hr := residual_smooth eq h (h.gate.qp.trans b)
  have slope : q ≤ Winner.inverseCost η T * vert R z := residual_slope eq h h'
  have hq := h.gate.qp
  have hp := Winner.inv_pos h.gate.ep h.gate.tp
  have nz : 0 < vert R z := pos_of_mul_pos_right (hq.trans_le slope) hp.le
  have c : |(along (d.axis none) R z)⁻¹| ≤ Winner.inverseCost η T := by
    rw [Jet.Frame.axis_along (t:=q⁻¹) _ _ rfl,mul_inv_rev,inv_inv,←div_eq_inv_mul,
      abs_of_pos (div_pos hq nz)]
    exact (div_le_iff₀ nz).mpr slope
  have tree := TrialPoly.tree_price (J:=fun _ => 0) (fun _ => le_rfl)
    hr cg sm nz.ne' (residual_graph eq h h') q (k+1)
  simp only [TrialPoly.toll,sum_const_zero,add_zero,one_mul] at tree
  refine le_trans tree ?_
  rw [Jet.Frame.tree]
  unfold horizontalCost
  apply sum_le_sum
  intro i _
  have mz : d.fee true i = 0 := by cases i <;> rfl
  change d.tree z R k true (tangent R (d.axis i).1 g) + d.fee true i * _ ≤ _
  rw [mz,zero_mul,add_zero]
  exact Jet.Frame.tree_bound d z hr nz.ne' (s:=none) (t:=q⁻¹) rfl (inv_ne_zero hq.ne')
    (tangent_smooth hr cg nz.ne' _) c k true le_rfl

def Horizontal (P : RowLaw p) (n : ℕ) (q a η T A : ℝ) :=
  ∀ j,∀ k : ℕ,k ≤ 2 →
    √(Dsize n p) * horizontalCost P n q a η T j 0 k ≤ A

theorem horizontal_mass [NeZero m] (eq : scatter P n 0 = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a 0))
    (hc : Horizontal P n q a η T A) : JetMass P n q a A := by
  intro j k lo hi
  cases k with
  | zero => omega
  | succ k =>
    exact (mul_le_mul_of_nonneg_left (horizontal_bound eq h h' j k)
      (Real.sqrt_nonneg _)).trans (hc j k (by omega))

end Observed
end Cubic
end Osc
end HD44.Six
