import HD44.ScatterTerms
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
/-- The remaining uniform estimates involve specified Gaussian probes and
individual intersection probabilities only. -/
def LocalProbeGoal (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          (∀ Y : Rows n p, good P M 1 δ ω Y →
            FittedResidual Y F q a A T κ M K (budget n 0 ω Y) J 1 L) ∧
          PopulationLocal P n F ω q a B T κ M K J 1 L

theorem from_residual (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (h : LocalProbeGoal η M κ K b ρ) : ProbeEstimates η M κ K b ρ := by
  let T := locationCost η K
  unfold LocalProbeGoal at h
  unfold ProbeEstimates
  dsimp only at h ⊢
  refine (h.and_eventually (eventually_ge_atTop
    (4*(meanFactor M T κ * base M T κ)))).mono ?_
  rintro A ⟨hA,big⟩
  refine hA.mono fun J hJ => hJ.mono fun L hL =>
    hL.mono fun δ hδ => hδ.mono fun B hB => ?_
  obtain ⟨τ,hτ,v⟩ := hB
  refine ⟨τ,hτ,?_⟩
  intro n p nn pp rt rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨fit,pop⟩ := v n p rt rs P law a ac q loc lo pos F fac ω eq
  have pa := central_shift (t:=a) ac (by simpa using half_pos ep |>.le)
  exact ⟨fun Y gy => complete_fit_size mn ep kp ku law fac loc lo rs gy.1 pa
    (by linarith only [big]) (fit Y gy),pop⟩

/-- This is an implication. LocalProbeGoal is an explicit outstanding
mathematical premise, not a theorem proved by this file. -/
theorem target_of_residual (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bounds : LocalProbeGoal η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_probes ep eu mn kp ku (from_residual ep mn kp ku bounds)

end SparseRank
end Counts
end HD44.Six
