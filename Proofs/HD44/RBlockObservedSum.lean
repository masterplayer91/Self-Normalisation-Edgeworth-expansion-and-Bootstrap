import HD44.RBlockObservedDef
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

structure Charge (y : Space p) (price : (Space p → ℝ) → ℝ) : Prop where
  zero : price 0 = 0
  add : ∀ {f g}, ContDiffAt ℝ ∞ f y → ContDiffAt ℝ ∞ g y →
    price (f + g) ≤ price f + price g
  sign : ∀ {f}, ContDiffAt ℝ ∞ f y → ∀ h : ℕ, price (fun x => (-1:ℝ)^h * f x) = price f

theorem full (d : Jet.Frame (Option (Slot p)) (Space p)) (y : Space p)
    (k : ℕ) : Charge y (d.cost y k true) where
  zero := d.zero_cost y k true
  add hf hg := d.cost_add y hf hg k true
  sign hf h := d.cost_sign y hf h k true

theorem first (d : Jet.Frame (Option (Slot p)) (Space p)) (y : Space p)
    (k : ℕ) : Charge y (horizontal d y k) where
  zero := by
    have hz (v : Space p) : along v (0 : Space p → ℝ) = fun _ => 0 := by
      funext z
      simp [along,Pi.zero_def]
    simp only [TrialPoly.horizontal,hz,d.zero_cost,sum_const_zero]
  add := by
    intro f g hf hg
    unfold TrialPoly.horizontal
    rw [←sum_add_distrib]
    apply sum_le_sum
    intro i _
    let v := d.axis (some i)
    have a : along v (f + g) =ᶠ[𝓝 y] along v f + along v g := by
      filter_upwards [diff_near hf,diff_near hg] with z h l
      change fderiv ℝ (fun w => f w + g w) z v = _
      rw [fderiv_add h l]
      rfl
    rw [d.congr y k true a]
    exact d.cost_add y (smooth_along hf v) (smooth_along hg v) k true
  sign := by
    intro f hf h
    apply sum_congr rfl
    intro i _
    let v := d.axis (some i)
    have a : along v (fun z => (-1:ℝ)^h * f z) =ᶠ[𝓝 y] fun z => (-1:ℝ)^h * along v f z := by
      filter_upwards [diff_near hf] with z hz
      rw [along,(hz.hasFDerivAt.const_mul _).fderiv]
      rfl
    rw [d.congr y k true a,d.cost_sign y (smooth_along hf v)]

theorem Charge.finite (h : Charge y price) {ι : Type} (s : Finset ι)
    (f : ι → Space p → ℝ) (hf : ∀ i ∈ s, ContDiffAt ℝ ∞ (f i) y) :
    price (fun z => ∑ i ∈ s, f i z) ≤ ∑ i ∈ s, price (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact h.zero.le
  | @insert i s hi ih =>
    have g : ∀ l ∈ s, ContDiffAt ℝ ∞ (f l) y := fun _ hl => hf _ (mem_insert_of_mem hl)
    have gs : ContDiffAt ℝ ∞ (fun z => ∑ l ∈ s, f l z) y := ContDiffAt.sum g
    simp only [sum_insert hi]
    exact (h.add (hf i (mem_insert_self ..)) gs).trans (add_le_add le_rfl (ih g))

end MinorSum

end Observed
end Cubic
end Osc
end HD44.Six
