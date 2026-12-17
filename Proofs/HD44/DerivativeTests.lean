import HD44.PopulationMajorant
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

set_option linter.unusedSectionVars false

open Wild45 (W₁ W₂)
variable {V : ℝ}

/-- Sufficient estimates at fixed n and p. The comparisons still involve
the conditional multiplier experiment and the random observed boundary. -/
def TrialComparisons (Y : Rows n p) (F : Mat p) (q a A T κ M K V J L : ℝ) :=
  ∀ ν, ν = W₁ ∨ ν = W₂ →
    let c := coeffAt ν (jetH q a) (jetG q a) Y
    let w := L*V
    let d := HD44.Six.scale J 1*V
    let z := fee M K T κ * goalRate n p
    FitEstimate ν Y F q a (a-c-w+d+z) A T κ V ∧
    FitEstimate ν Y F q a (a-c+w-d-z) A T κ V

def ObservedComparisons (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a B T κ M K J L : ℝ) :=
  ∀ sign ∈ ({-1,1} : Set ℝ), Estimate (sample P n)
    (observedSet ω q a M K T κ J 1 L sign) n F q B T κ (goalRate n p)
      (fun _ => 0) (popApprox P n F q a)

def DerivativeTests (P : RowLaw p) (n : ℕ) (F : Mat p) (ω : Weights p C)
    (q a A B T κ M K J L δ : ℝ) :=
  (∀ Y : Rows n p, good P M 1 δ ω Y →
    PairScatter Y F q a A (budget n 0 ω Y) ∧
    TrialComparisons Y F q a A T κ M K (budget n 0 ω Y) J L) ∧
  Tilt.PointBound n F q a M B ∧ ObservedComparisons P n F ω q a B T κ M K J L

theorem estimates_of_derivatives (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (an : 0 ≤ A) (law : Laws P M κ K b ρ) (fac : Factor P F) (ac : a ∈ Set.Icc η (1-η))
    (loc : Location n p q T) (lo : lowerChart P n M 4 q η)
    (pos : located p q η (stepSize η) K) (rs : goalRate n p < window η M K T κ)
    (sm : price K T (exp 4)*goalRate n p ≤ η/4)
    {ω : Weights p C} (tests : DerivativeTests P n F ω q a A B T κ M K J L δ) :
    (∀ Y : Rows n p, good P M 1 δ ω Y →
      FittedResidual Y F q a A T κ M K (budget n 0 ω Y) J 1 L) ∧
    PopulationLocal P n F ω q a B T κ M K J 1 L := by
  have pa := central_shift (t:=a) ac (by simpa using (half_pos ep).le)
  have r := regime mn kp (lt_min_iff.mp rs).1
  refine ⟨fun Y gy => ?_, ?_,tests.2.2⟩
  · have f := Tilt.fitted_central mn ep kp ku law loc lo rs gy.1 pa
    exact paired_fitted f an (tests.1 Y gy).1 (tests.1 Y gy).2
  · have u := Tilt.pop_central kp ku ep law fac loc pos r sm pa
    exact Tilt.population_size u law.mom r.small.le tests.2.1

/-- This remains a proposition to prove. No smoothness, integrability,
convergence or inverse regularity hypotheses are requested. -/
def UniformDerivativeTests (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ L in atTop, ∃ᶠ δ in 𝓝[>] (0:ℝ),
    ∃ᶠ B in atTop, ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ → price K T (exp 4)*goalRate n p ≤ η/4 →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          DerivativeTests P n F ω q a A B T κ M K J L δ

theorem residual_from_uniform (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (tests : UniformDerivativeTests η M κ K b ρ) : LocalProbeGoal η M κ K b ρ := by
  let T := locationCost η K
  unfold UniformDerivativeTests at tests
  unfold LocalProbeGoal
  dsimp only at tests ⊢
  refine (tests.and_eventually (eventually_ge_atTop (0:ℝ))).mono ?_
  rintro A ⟨hA,an⟩
  refine hA.mono fun J hJ => hJ.mono fun L hL =>
    hL.mono fun δ hδ => hδ.mono fun B hB => ?_
  obtain ⟨τ,hτ,v⟩ := hB
  obtain ⟨u,up,hu⟩ := Metric.mem_nhds_iff.mp (central_room ep B K T)
  refine ⟨min τ u,lt_min hτ up,?_⟩
  intro n p nn pp rt rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨rt',ru⟩ := lt_min_iff.mp rt
  have mem : goalRate n p ∈ Metric.ball (0:ℝ) u := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos goal_pos]
  have sm := (hu mem).1
  exact estimates_of_derivatives ep mn kp ku an law fac ac loc lo pos rs sm
    (v n p rt' rs sm P law a ac q loc lo pos F fac ω eq)

/-- Conditional on the uniform estimates. -/
theorem target_of_derivative_tests (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (tests : UniformDerivativeTests η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_residual ep eu mn kp ku (residual_from_uniform ep mn kp ku tests)

end SparseRank
end Counts
end HD44.Six
