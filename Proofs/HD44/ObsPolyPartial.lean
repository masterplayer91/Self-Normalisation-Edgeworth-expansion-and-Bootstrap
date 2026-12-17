import HD44.ObsPolyImplicit
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal BigOperators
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
open Counts.SparseRank.TrialPoly (branch_smooth firstCross)
variable {Q : CovArray p}


section Partial
open Steps
variable {X V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {f : X × V → ℝ} {g h : V → ℝ} {x₀ : X} {y₀ : V}

theorem jet_congr (vs : List V) (eq : g =ᶠ[𝓝 y₀] h) : Steps.jet vs g y₀ = Steps.jet vs h y₀ := by
  induction vs generalizing g h with
  | nil => exact eq.eq_of_nhds
  | cons v vs ih =>
    apply ih
    filter_upwards [(show fderiv ℝ g =ᶠ[𝓝 y₀] fderiv ℝ h from eq.fderiv)] with y ey
    exact congrArg (fun l : V →L[ℝ] ℝ => l v) ey

theorem partial_jet (hf : ContDiffAt ℝ ∞ f (x₀,y₀)) (vs : List V) :
    ∀ᶠ x in 𝓝 x₀, Steps.jet vs (fun y => f (x,y)) y₀ =
      Steps.jet (vs.map fun v => ((0:X),v)) f (x,y₀) := by
  induction vs generalizing f with
  | nil => exact Eventually.of_forall fun _ => rfl
  | cons v vs ih =>
    have hv := ih (smooth_along hf (0,v))
    have a : ∀ᶠ z in 𝓝 (x₀,y₀), DifferentiableAt ℝ f z :=
      ((hf.of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)).eventually (by simp)).mono
        fun z h => h.differentiableAt le_rfl
    rw [nhds_prod_eq] at a
    filter_upwards [hv,a.curry] with x hx hdx
    rw [List.map_cons,Steps.jet,Steps.jet,←hx]
    apply jet_congr
    filter_upwards [hdx] with y hy
    have l : HasFDerivAt (fun z => (x,z)) (ContinuousLinearMap.inr ℝ X V) y :=
      (hasFDerivAt_const x y).prodMk (hasFDerivAt_id y)
    have d := hy.hasFDerivAt.comp y l
    unfold Steps.along
    change fderiv ℝ (f ∘ fun z => (x,z)) y v = _
    rw [d.fderiv]
    rfl

theorem smooth_partial (hf : ContDiffAt ℝ ∞ f (x₀,y₀)) (vs : List V) :
    ContDiffAt ℝ ∞ (fun x => Steps.jet vs (fun y => f (x,y)) y₀) x₀ :=
  ((smooth_jet hf (vs.map fun v => ((0:X),v))).comp x₀
    (show ContDiffAt ℝ ∞ (fun x => (x,y₀)) x₀ from contDiffAt_id.prodMk contDiffAt_const)
    ).congr_of_eventuallyEq (partial_jet hf vs)

end Partial

end Observed
end Cubic
end Osc
end HD44.Six
