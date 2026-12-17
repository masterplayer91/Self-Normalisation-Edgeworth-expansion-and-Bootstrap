import HD44.RBlockObservedSheetDef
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


namespace Sheets
variable (d : Jet.Frame (Slot p) (Slot p → ℝ)) (x : Slot p → ℝ) (k : ℕ)
variable {f g : (Slot p → ℝ) → ℝ}

theorem split (f : (Slot p → ℝ) → ℝ) :
    d.cost x (k+1) true f = |f x| + positiveCost d x k f := rfl

theorem centered_cost (f : (Slot p → ℝ) → ℝ) :
    positiveCost d x k f = d.cost x (k+1) true (fun y => f y - f x) := by
  rw [split]
  have e (v) : along v (fun y => f y - f x) = along v f := by
    funext w
    rw [along,along,fderiv_sub_const]
  simp [positiveCost,e]

theorem add (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) :
    positiveCost d x k (f + g) ≤ positiveCost d x k f + positiveCost d x k g := by
  rw [centered_cost,centered_cost,centered_cost]
  have e : (fun y => (f + g) y - (f + g) x) =
      (fun y => f y - f x) + (fun y => g y - g x) := by
    funext y
    simp only [Pi.add_apply]
    ring
  rw [e]
  exact d.cost_add x (hf.sub contDiffAt_const) (hg.sub contDiffAt_const) _ _

theorem sign (hf : ContDiffAt ℝ ∞ f x) (j : ℕ) :
    positiveCost d x k (fun y => (-1:ℝ)^j * f y) = positiveCost d x k f := by
  rw [centered_cost,centered_cost]
  simp only [←mul_sub]
  exact d.cost_sign x (hf.sub contDiffAt_const) _ _ _

theorem finite {ι : Type} (s : Finset ι) (F : ι → (Slot p → ℝ) → ℝ)
    (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (F i) x) :
    positiveCost d x k (fun y => ∑ i ∈ s, F i y) ≤ ∑ i ∈ s, positiveCost d x k (F i) := by
  simp only [centered_cost,←sum_sub_distrib]
  exact d.cost_sum x s (fun i y => F i y - F i x)
    (fun i hi => (hf i hi).sub contDiffAt_const) _ _

theorem tally_bound {F : (Slot p → ℝ) → Counts.Sheet p}
    (hf : ∀ I : Finset (Fin p), I.card ≤ order n p → ContDiffAt ℝ ∞ (fun y => F y I) x) :
    positiveCost d x k (fun y => tally n (F y)) ≤
      ∑ j ∈ Finset.range (order n p+1), ∑ I ∈ (univ : Finset (Fin p)).powersetCard j,
        positiveCost d x k (fun y => F y I) := by
  let sets := fun j => (univ : Finset (Fin p)).powersetCard j
  let layer (j : ℕ) := fun y => ∑ I ∈ sets j, F y I
  let signed (j : ℕ) := fun y => (-1:ℝ)^j * layer j y
  let hs := Finset.range (order n p+1)
  have s (j) (hj : j ∈ hs) : ∀ I ∈ sets j, ContDiffAt ℝ ∞ (fun y => F y I) x :=
    fun I hi => hf I ((mem_powersetCard.mp hi).2.le.trans
      (Nat.le_of_lt_succ (mem_range.mp hj)))
  have sl (j) (hj : j ∈ hs) : ContDiffAt ℝ ∞ (layer j) x := ContDiffAt.sum (s j hj)
  have sn (j) (hj : j ∈ hs) : ContDiffAt ℝ ∞ (signed j) x := contDiffAt_const.mul (sl j hj)
  refine (finite d x k hs signed sn).trans ?_
  apply sum_le_sum
  intro j hj
  dsimp only [signed]
  rw [sign d x k (sl j hj)]
  exact finite d x k (sets j) (fun I y => F y I) (s j hj)

end Sheets

end Observed
end Cubic
end Osc
end HD44.Six
