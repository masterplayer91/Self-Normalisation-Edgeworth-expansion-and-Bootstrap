import HD44.RScoreAll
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


open Wild45 (W₁ W₂)
open HD44.Six.Uniform.Cubic (UniformFitReduction)
variable {ω : Weights p C} {S V D R₀ c₀ τ j₀ L₀ : ℝ}


open Osc.Cubic.Observed
variable {U : ℝ}
def TrialInputs (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (ω : Weights p C)
    (q a M K T κ A S J L δ η R₀ j₀ L₀ c₀ : ℝ) : Prop :=
  ∀ Y : Rows n p, good P M 1 δ ω Y →
    let V := budget n 0 ω Y
    ∀ ν, ν = W₁ ∨ ν = W₂ →
      let c := coeffAt ν (jetH q a) (jetG q a) Y
      let d := HD44.Six.scale J 1*V
      let z := fee M K T κ * goalRate n p
      (padded η (a-c-L*V+d+z) →
        TrialPoly.TrialData ν Y F ω q a (a-c-L*V+d+z) A M S T κ 1 η R₀ j₀ L₀ c₀) ∧
      (padded η (a-c+L*V-d-z) →
        TrialPoly.TrialData ν Y F ω q a (a-c+L*V-d-z) A M S T κ (-1) η R₀ j₀ L₀ c₀)

def ObservedInputs (P : RowLaw p) (n : ℕ) [NeZero n] (F : Mat p) (ω : Weights p C)
    (q a M T κ δ B Z H η : ℝ) : Prop :=
  (∃ U : ℝ, Horizontal P n q a η T U ∧ massPrice M (2*U) ≤ Z) ∧
  LineCost P n M q a η T δ ω H ∧
  KernelEstimate (sample P n) (popLinear n p) (polynomials P n q a) n F q B T κ
    (goalRate n p) (fun _ => 0) (popApprox P n F q a)

def RemainingBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ S : ℝ, 0 ≤ S ∧ ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ Z in atTop, ∃ H : ℝ, ∃ᶠ L in atTop,
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop,
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ L₀ : ℝ, 0 ≤ L₀ ∧
    ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          TrialInputs P n F ω q a M K T κ A S J L δ η R₀ j₀ L₀ c₀ ∧
          ObservedInputs P n F ω q a M T κ δ B Z H η


/-- All relative Gaussian estimates are consequences of the original law,
the small-rate window and the chart data supplied by the reduction. -/
theorem analytic_of_remaining (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (h : RemainingBounds η M κ K b ρ) : UniformAnalyticBounds η M κ K b ρ := by
  let T := locationCost η K
  let E := Tilt.Jet.Score.price η T κ
  apply analytic_for_bounds ep kp (Tilt.Jet.Score.price_one kp η T)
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
  rintro B ⟨R₀,rp,c₀,cp,L₀,ln,hb⟩
  refine ⟨R₀,rp,c₀,cp,L₀,ln,?_⟩
  intro j₀ jp
  obtain ⟨τ,tp,hh⟩ := hb j₀ jp
  obtain ⟨u,up,hu⟩ := Metric.mem_nhds_iff.mp (central_room ep B K T)
  have wp := relativeWindow_pos mn ep kp K T E (stepSize η)
  refine ⟨min τ (min u (relativeWindow η M K T κ E (stepSize η))), lt_min tp (lt_min up wp),?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨rτ,ruw⟩ := lt_min_iff.mp rate
  obtain ⟨ru,rw⟩ := lt_min_iff.mp ruw
  have mem : goalRate n p ∈ Metric.ball (0:ℝ) u := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos goal_pos]
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have r := regime mn kp (lt_min_iff.mp rs).1
  have tiny := (window_bills mn ep (step_pos ep) rw).2.1
  obtain ⟨fit,obs,marked,ker⟩ := hh n p rτ rs P law a ac q loc lo pos F fac ω eq
  exact ⟨fun Y ok => ⟨fitted_relative_all mn ep kp ku law loc lo rs ok.1 pa le_rfl,fit Y ok⟩,
    obs,population_derivatives ep kp ku law fac loc pos r (hu mem).1 pa le_rfl,
    chart_derivatives mn ep kp ku law loc pos tiny rs pa le_rfl,marked,ker⟩

/-- Conditional on the trial and observed estimates in RemainingBounds. -/
theorem target_of_remaining_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (bounds : RemainingBounds η M κ K b ρ) : HD44.Target η M κ K b ρ :=
  target_of_analytic_bounds ep eu mn kp ku bp ru (analytic_of_remaining ep mn kp ku bounds)

end SparseRank
end Counts
end HD44.Six
