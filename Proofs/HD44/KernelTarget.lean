import HD44.KernelPaths
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Counts
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair

open scoped Classical
variable {q : ℝ} {F : Mat p}

variable [NeZero p] [NeZero n] {Z : ℝ}

open Winner (dot freq likelihood translated_mass)
open Matrix
variable {I : Finset (Fin p)} {x y : Vec p}

variable {E : Set (Vec p)} {g h : Vec p}

variable {us vs : List (Vec p)} {z : Vec p}

variable {f f' : Vec p → ℝ}

variable {Q G W : Mat p}

namespace SparseRank
variable {Y : Rows n p}

set_option linter.unusedSectionVars false
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {σ h : ℝ}
open Correction

def UniformKernelBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ S : ℝ, 0 ≤ S ∧ ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ Z in atTop, ∃ H : ℝ, ∃ᶠ L in atTop,
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          DesignKernels P n F ω q a M K T κ A S J L δ ∧
          Nonempty (PopulationKernel P n F ω q a M T κ δ B Z H)


/-- This direction proves the sharp-event input from the two kernel comparisons.
   The reverse implication is not assumed. -/
theorem kernels_to_taylor (h : UniformKernelBounds η M κ K b ρ) :
    UniformTaylorIntegrals η M κ K b ρ := by
  obtain ⟨S,sn,rest⟩ := h
  refine ⟨S,sn,rest.mono ?_⟩
  intro A ha
  refine ha.mono ?_
  intro J hj
  refine hj.mono ?_
  rintro Z ⟨H,hz⟩
  refine ⟨H,hz.mono ?_⟩
  intro L hl
  refine hl.mono ?_
  intro δ hd
  refine hd.mono ?_
  rintro B ⟨τ,pos,hb⟩
  refine ⟨τ,pos,?_⟩
  intro n p hn hp rs rw P law a ha q loc lo st F fac ω eq
  obtain ⟨fit,pop⟩ := hb n p rs rw P law a ha q loc lo st F fac ω eq
  exact ⟨design_kernels fit,population_kernel pop⟩

/-- Conditional endpoint. A proof of UniformKernelBounds is still needed. -/
theorem target_of_kernel_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (kernels : UniformKernelBounds η M κ K b ρ) : HD44.Target η M κ K b ρ :=
  target_of_taylor_integrals ep eu mn kp ku bp ru (kernels_to_taylor kernels)
end SparseRank
end Counts
end HD44.Six
