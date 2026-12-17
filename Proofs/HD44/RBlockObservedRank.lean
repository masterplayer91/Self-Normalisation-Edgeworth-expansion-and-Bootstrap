import HD44.RBlockObservedSum
import HD44.RBlockObservedVertical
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
variable {W : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}



open TrialPoly (horizontal firstBudget frame)

variable {A' B' : ℝ}


namespace MinorSum

variable {y : Space p} {price : (Space p → ℝ) → ℝ}

theorem smooth [NeZero m] (eq : scatter P n y.1 = gram D)
    (h : Central n D q η T a) (rp : 0 < y.2)
    (I : Finset (Fin p)) (hi : I.card ≤ order n p) :
    ContDiffAt ℝ ∞ (rankMinor P n I) y := by
  have hr := block_regular h.gate.safeX h.reg y.2 rp I hi
  let F := fun z : Space p => ((scatter P n z.1 - gram D,(0:ℝ)),z.2)
  have sf : ContDiffAt ℝ ∞ F y :=
    ((((smooth_scatter P n).contDiffAt.comp _ contDiffAt_fst).sub contDiffAt_const).prodMk
      contDiffAt_const).prodMk contDiffAt_snd
  have fr : F y = (0,y.2) := by simp [F,eq,Prod.mk_zero_zero]
  rw [←fr] at hr
  have c := hr.comp y sf
  have e : (fun z : Space p => hits (localRows (sym (gram D+(F z).1.1)) I).2 (F z).2 I)
      = rankMinor P n I := by
    funext z
    have e' : gram D + (F z).1.1 = scatter P n z.1 := by
      dsimp only [F]
      abel
    rw [e',sym_scatter]
    rfl
  rw [← e]
  exact c

theorem Charge.bound (h : Charge y price)
    (sm : ∀ I : Finset (Fin p), I.card ≤ order n p → ContDiffAt ℝ ∞ (rankMinor P n I) y)
    (hc : ContDiffAt ℝ ∞ (correctionAt P n q a) y.1) :
    price (residual P n q a) ≤ rankTotal P n price +
      price (fun w => correctionAt P n q a w.1) := by
  let sets := fun j => (univ : Finset (Fin p)).powersetCard j
  let layer (j : ℕ) := fun z => ∑ I ∈ sets j, rankMinor P n I z
  let signed (j : ℕ) := fun z => (-1:ℝ)^j * layer j z
  let hs := Finset.range (order n p+1)
  have s (j) (hj : j ∈ hs) : ∀ I ∈ sets j, ContDiffAt ℝ ∞ (rankMinor P n I) y :=
    fun I hi => sm I ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  have sl (j) (hj : j ∈ hs) : ContDiffAt ℝ ∞ (layer j) y := ContDiffAt.sum (s j hj)
  have sn (j) (hj : j ∈ hs) : ContDiffAt ℝ ∞ (signed j) y := contDiffAt_const.mul (sl j hj)
  have sr : ContDiffAt ℝ ∞ (fun z => ∑ j ∈ hs, signed j z) y := ContDiffAt.sum sn
  have sc : ContDiffAt ℝ ∞ (fun z : Space p => correctionAt P n q a z.1) y :=
    hc.comp y contDiffAt_fst
  refine (h.add sr sc).trans (add_le_add ((h.finite hs signed sn).trans ?_) le_rfl)
  apply sum_le_sum
  intro j hj
  dsimp only [signed]
  rw [h.sign (sl j hj)]
  exact h.finite (sets j) (rankMinor P n) (s j hj)

end MinorSum

end Observed
end Cubic
end Osc
end HD44.Six
