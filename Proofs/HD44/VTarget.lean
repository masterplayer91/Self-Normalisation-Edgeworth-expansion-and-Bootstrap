import HD44.VObserved
import HD44.UEmpirical
import HD44.UWaveObserved
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction
open Osc.Cubic.Observed
set_option maxHeartbeats 2500000
set_option linter.unusedSectionVars false
variable {η M κ K b ρ : ℝ}

open Uniform.Cubic
open Osc.Retain (density lowPart Reduced signedDensity observed_match)
variable {n p k : ℕ} [NeZero n] [NeZero p]
variable {P : RowLaw p} {F : Mat p} {I : Finset (Fin p)}
variable {Y : Faces n p} {D : Set (Rows n p)} {a t : Vec p}
variable {q B L G J c σ z T : ℝ}

open Osc.Retain (region)

/-- Open. Uniform comparison of the low-frequency integral, signed reference
mass and spatial tails at the two displacements of the observed threshold. -/
def ObservedLowBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∀ A : ℝ, 1 ≤ A → ∃ c L G : ℝ, 0 < c ∧ 0 ≤ L ∧ 0 ≤ G ∧
    ∀ J : ℝ, 1 ≤ J → ∀ R : ℝ, 0 ≤ R →
    ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ f : Fin p → Osc.Cubic p, ObservedReady P n q a A R T κ J c L G f →
          ObservedComparisonsLow P (polynomials P n q a) (baseLevel P n q a)
            (region n f R) F q B T κ J c L G (popApprox P n F q a)

theorem observed_integrals_from_low (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ)
    (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (obs : ObservedLowBounds η M κ K b ρ) :
    ObservedIntegralBounds η M κ K b ρ := by
  obtain ⟨A,ap,high⟩ := observed_high ep mn kp ku bp ru
  obtain ⟨c,L,G,cp,ln,gn,low⟩ := obs A ap
  obtain ⟨J,jp,R,rn,τ₀,p₀,h⟩ := high c L G cp ln gn
  refine (low J jp R rn).mono ?_
  rintro B ⟨τ₁,p₁,w⟩
  refine ⟨min τ₀ τ₁,lt_min p₀ p₁,?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac
  obtain ⟨r₀,r₁⟩ := lt_min_iff.mp rate
  obtain ⟨f,ready⟩ := h n p r₀ rs P law a ac q loc lo pos F fac
  have guard := ready.2.2.2.1
  have red := ready.2.2.2.2
  exact observed_kernel_of_low red guard (w n p r₁ rs P law a ac q loc lo pos F fac f ready)

/-- Conditional. Both remaining inputs concern the low-frequency expansion
and spatial comparison, one in each experiment. -/
theorem target_of_low_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (fit : SpatialFittedBounds η M κ K b ρ)
    (obs : ObservedLowBounds η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_probability_bounds ep eu mn kp ku bp ru fit
    (observed_integrals_from_low ep mn kp ku bp ru obs)

end HD44.Six.Counts.SparseRank
