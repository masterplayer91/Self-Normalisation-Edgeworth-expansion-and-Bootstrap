import HD44.WZMassStencilBase
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (On extendI selectSigns select_abs signDir len)
open TrialPoly (innerBall ball_meas)
open Winner (freq)
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {I : Finset (Fin p)} {Y : Rows n p}
variable {P : RowLaw p} {M κ K b ρ T q t G R η : ℝ}
variable {s d θ : Vec p} {x : I → ℝ}


variable {A B H C : ℝ} {f : (I → ℝ) → (I → ℝ) → ℂ}
variable {jet : (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ}

open StencilMass

/-- Fourth-order inversion commutes with the five-node stencil, including
at zero step size where the nodes coalesce. -/
theorem mass4 (n : ℕ) [NeZero n] (f : ℝ → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (z : Vec p) (h : ℝ)
    (good : ∀ s ∈ ({2*h, -(2*h),h,-h,0} : Finset ℝ), GoodMass n (f s)) :
    fullMass I z (fun u x v => stencil4 (fun s => f s u x v) h) =
      delta4 (fun s => fullMass I z (f s)) h := by
  simp_rw [four,four_real]
  exact mass_linear n univ (coef4 h) (fun i => f (node4 h i))
    (fun i _ => (good _ (mem4 h i)).1) (fun i _ => (good _ (mem4 h i)).2) z

/-- The ordered pair stencil is the tensor product of the two
third-order stencils, so all sixteen signed terms are retained. -/
theorem mass33 (n : ℕ) [NeZero n]
    (f : ℝ → ℝ → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (z : Vec p) (h : ℝ)
    (good : ∀ s ∈ ({2*h, -(2*h),h,-h} : Finset ℝ),
      ∀ t ∈ ({2*h, -(2*h),h,-h} : Finset ℝ), GoodMass n (f s t)) :
    fullMass I z (fun u x v => stencil33 (fun s t => f s t u x v) h) =
      delta33 (fun s t => fullMass I z (f s t)) h := by
  simp_rw [StencilMass.paired,paired_real]
  exact mass_linear n univ (fun i : Fin 4 × Fin 4 => coef3 h i.1 * coef3 h i.2)
    (fun i => f (node3 h i.1) (node3 h i.2))
    (fun i _ => (good _ (mem3 h i.1) _ (mem3 h i.2)).1)
    (fun i _ => (good _ (mem3 h i.1) _ (mem3 h i.2)).2) z

/-- The diagonal stencil has the normalization used by the guarded
diagonal finite difference. -/
theorem mass22 (n : ℕ) [NeZero n] (f : ℝ → (I → Bool) → (I → ℝ) → (I → ℝ) → ℂ)
    (z : Vec p) (h : ℝ)
    (good : ∀ s ∈ ({2*h,h,0} : Finset ℝ), GoodMass n (f s)) :
    fullMass I z (fun u x v => stencil22 (fun s => f s u x v) h) =
      (2*h^2)⁻¹ * (fullMass I z (f (2*h)) - 2*fullMass I z (f h) +
        fullMass I z (f 0)) := by
  rw [two_real (fun s => fullMass I z (f s)) h]
  simp_rw [two]
  exact mass_linear n univ (coef2 h) (fun i => f (node2 h i))
    (fun i _ => (good _ (mem2 h i)).1) (fun i _ => (good _ (mem2 h i)).2) z
end HD44.Six.Counts.SparseRank.Tiles
