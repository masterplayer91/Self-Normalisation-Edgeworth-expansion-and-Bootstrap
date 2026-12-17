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


namespace HorizontalOnly
variable {f : (Slot p → ℝ) → ℝ} {y : Space p}

theorem project (hf : ContDiffAt ℝ ∞ f y.1) (v : Space p) :
    along v (fun z : Space p => f z.1) =ᶠ[𝓝 y] fun z => along v.1 f z.1 := by
  have t : Tendsto (@Prod.fst (Slot p → ℝ) ℝ) (𝓝 y) (𝓝 y.1) := continuous_fst.continuousAt
  filter_upwards [t.eventually (diff_near hf)] with w hw
  have h := hw.hasFDerivAt.comp w (hasFDerivAt_fst (𝕜:=ℝ) (p:=w))
  exact DFunLike.congr_fun h.fderiv v

/-- Every derivative containing a vertical differentiation of the correction
vanishes locally. This equality preserves the fee on each horizontal label. -/
theorem cost (hf : ContDiffAt ℝ ∞ f y.1) (q : ℝ)
    (J : Slot p → ℝ) (nn : ∀ i,0 ≤ J i) (k : ℕ) (b : Bool) :
    (frame q J nn).cost y k b (fun z => f z.1) = (slotFrame J nn).cost y.1 k b f := by
  induction k generalizing f b with
  | zero => rfl
  | succ k ih =>
    let d := frame q J nn
    have hn : along (d.axis none) (fun z : Space p => f z.1) =ᶠ[𝓝 y] fun _ => 0 := by
      refine (project hf _).trans ?_
      exact Eventually.of_forall fun z => (fderiv ℝ f z.1).map_zero
    rw [Jet.Frame.cost,Jet.Frame.cost,Fintype.sum_option,d.congr y _ _ hn,d.congr y _ _ hn,
      d.zero_cost,d.zero_cost,mul_zero,add_zero,zero_add]
    refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
    have e := project hf (d.axis (some i))
    rw [d.congr y _ _ e,d.congr y _ _ e,ih (smooth_along hf _),ih (smooth_along hf _)]
    rfl

theorem first (hf : ContDiffAt ℝ ∞ f y.1) (q : ℝ)
    (J : Slot p → ℝ) (nn : ∀ i,0 ≤ J i) (k : ℕ) :
    horizontal (frame q J nn) y k (fun z => f z.1) =
      ∑ i, (slotFrame J nn).cost y.1 k true (along ((slotFrame J nn).axis i) f) := by
  apply sum_congr rfl
  intro i _
  have e := project hf ((frame q J nn).axis (some i))
  rw [(frame q J nn).congr y _ _ e,cost (smooth_along hf _)]
  rfl

end HorizontalOnly

end Observed
end Cubic
end Osc
end HD44.Six
