import HD44.ObsPolyResidual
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


def vertFace (P : RowLaw p) (n : ℕ) (j : Fin p) (z : Space p) :=
  √(scatter P n z.1 j j) / √(n:ℝ) * z.2

def graphAt (P : RowLaw p) (n : ℕ) (q a : ℝ) (x : Slot p → ℝ) :=
  (x,shiftedLevel P n q a x)

def unshiftedCost (P : RowLaw p) (n : ℕ) (q a η T : ℝ) (j : Fin p)
    (x : Slot p → ℝ) (k : ℕ) (J : Slot p → ℝ) (nn : ∀ s,0 ≤ J s) :=
  let z := graphAt P n q a x
  let d := TrialPoly.frame q J nn
  let g := vertFace P n j
  let c := d.cost z k true (residual P n q a)
  Jet.Frame.loss (Winner.inverseCost η T) c k * d.cost z k true (fun w => g w - g z)

theorem insensitive (f : (Slot p → ℝ) → ℝ) (c : ℝ) (pk : 1 ≤ k) (t : Fin k → Slot p) :
    entryD (fun y => f y - c) x₀ k t = entryD f x₀ k t := by
  cases k with
  | zero => omega
  | succ k =>
    have eq : fderiv ℝ (fun y => f y-c) = fderiv ℝ f := by
      funext y
      rw [fderiv_sub_const]
    rw [entryD,entryD,iteratedFDeriv_succ_apply_right,iteratedFDeriv_succ_apply_right,eq]

theorem vert_smooth [NeZero m] (eq : scatter P n x₀ = gram D) (sd : safe D)
    (j : Fin p) (r : ℝ) : ContDiffAt ℝ ∞ (vertFace P n j) (x₀,r) := by
  have diag : 0 < scatter P n x₀ j j := by
    rw [eq,←Real.sqrt_pos,←norm_gram]
    exact lt_of_le_of_ne (sqrt_nonneg _) (Ne.symm (sd j))
  have sj := (contDiff_pi.mp (contDiff_pi.mp (smooth_scatter P n) j) j).contDiffAt (x:=x₀)
  exact ((((sj.sqrt diag.ne').div_const (√(n:ℝ))).comp (x₀,r) contDiffAt_fst)).mul contDiffAt_snd

theorem price_bound [NeZero m] (eq : scatter P n x₀ = gram D)
    (h : Central n D q η T a)
    (h' : Central n D q η T (a-correctionAt P n q a x₀))
    (j : Fin p) (pk : 1 ≤ k) (J : Slot p → ℝ) (nn : ∀ s,0 ≤ J s) :
    (∑ t,TrialPoly.toll J t * |entryD (movingFace P n q a j) x₀ k t|) ≤
      unshiftedCost P n q a η T j x₀ k J nn := by
  let z := graphAt P n q a x₀
  let d := TrialPoly.frame q J nn
  let R := residual P n q a
  let g := vertFace P n j
  let f : Space p → ℝ := fun w => g w - g z
  have cg : ContDiffAt ℝ ∞ f z := (vert_smooth eq h.gate.safeX j _).sub contDiffAt_const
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
  have tree := TrialPoly.tree_price nn hr cg sm nz.ne' (residual_graph eq h h') q k
  have e := Jet.Frame.tree_bound d z hr nz.ne' (s:=none) (t:=q⁻¹) rfl (inv_ne_zero hq.ne')
    cg c k true le_rfl
  refine le_trans ?_ (tree.trans e)
  apply sum_le_sum
  intro t _
  exact (congrArg (fun w => TrialPoly.toll J t * |w|)
    (insensitive (x₀:=x₀) (movingFace P n q a j) (g z) pk t)).symm.le

end Observed
end Cubic
end Osc
end HD44.Six
