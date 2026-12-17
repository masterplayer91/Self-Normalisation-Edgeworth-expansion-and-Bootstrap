import HD44.AssemblePopulation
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

/-- Numeric bounds at the concrete trial levels and on the fixed population polynomial.
All constants are selected before the sample size, dimension, law, and central level. -/
def UniformAnalyticBounds (η M κ K b ρ : ℝ) : Prop :=
  let T := locationCost η K
  ∃ S : ℝ, 0 ≤ S ∧ ∃ᶠ A in atTop, ∃ᶠ J in atTop, ∃ᶠ Z in atTop, ∃ H : ℝ, ∃ᶠ L in atTop,
    ∃ᶠ δ in 𝓝[>] (0:ℝ), ∃ᶠ B in atTop,
    1 ≤ A ∧ 2*reserveMass A K T+1 ≤ J ∧ fee M K T κ ≤ L ∧ Constants η J 1 L δ ∧
    δ ≤ TrialPoly.shiftLimit T (trialCost S M) ∧
    ∃ D U : ℝ, 1 ≤ D ∧ 1 ≤ D*fittedBase M T κ ∧
    FaceBudget η T K M (6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ))) A B U ∧
    ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ L₀ : ℝ, 0 ≤ L₀ ∧
    ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ a ∈ Set.Icc η (1-η), ∀ q, Location n p q T →
        lowerChart P n M 4 q η → located p q η (stepSize η) K →
        ∀ F : Mat p, Factor P F →
        ∀ ω : Weights p (reserveMass A K T), ω.w = invoice F q A →
          DesignData P n F ω q a M K T κ A S J L δ η D R₀ j₀ L₀ c₀ ∧
          PopulationData P n F ω q a M T κ δ B Z H η D

theorem analytic_to_kernels (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (h : UniformAnalyticBounds η M κ K b ρ) : UniformKernelBounds η M κ K b ρ := by
  let T := locationCost η K
  obtain ⟨S,sn,rest⟩ := h
  refine ⟨S,sn,rest.mono ?_⟩
  intro A ha
  refine ha.mono ?_
  intro J hj
  refine hj.mono ?_
  rintro Z ⟨H,hz⟩
  refine ⟨shiftMass ((1+4*M)^4) H,hz.mono ?_⟩
  intro L hl
  refine hl.mono ?_
  intro δ hd
  refine hd.mono ?_
  rintro B ⟨ap,jl,fl,cst,ds,D,U,dn,fb,costs,R₀,rp,c₀,cp,L₀,ln,hh⟩
  have tu : 1 ≤ T := one_location ep K
  obtain ⟨j₀,jp,ν,vp,red⟩ := Uniform.Cubic.kernel_from_low mn kp rp cp ln ku.le tu
    (div_pos (TrialPoly.level_pos tu) (by norm_num : (0:ℝ)<4))
  obtain ⟨τ,tp,hb⟩ := hh j₀ jp
  obtain ⟨u,up,hu⟩ := Metric.mem_nhds_iff.mp (central_room ep B K T)
  have rwpos := relativeWindow_pos mn ep kp K T D (stepSize η)
  refine ⟨min (min ν τ) (min u (min (Mill.limit η M K) (relativeWindow η M K T κ D (stepSize η)))),
    lt_min (lt_min vp tp) (lt_min up (lt_min (limit_pos η M K mn) rwpos)),?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  obtain ⟨rν,rτ⟩ := lt_min_iff.mp r₁
  obtain ⟨ru,r₃⟩ := lt_min_iff.mp r₂
  obtain ⟨rl,rw⟩ := lt_min_iff.mp r₃
  have mem : goalRate n p ∈ Metric.ball (0:ℝ) u := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos goal_pos]
  obtain ⟨fit,pop⟩ := hb n p rτ rs P law a ac q loc lo pos F fac ω eq
  exact ⟨concrete_design red rν mn kp ku law fac loc lo rs rl cst ac ap dn fb costs sn ds eq jl fl fit,
    concrete_population mn ep kp ku law fac loc rs pos rw dn fb costs (hu mem).1 ac pop⟩

/-- Conditional. The analytic estimates in UniformAnalyticBounds remain to be proved. -/
theorem target_of_analytic_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (bounds : UniformAnalyticBounds η M κ K b ρ) : HD44.Target η M κ K b ρ :=
  target_of_kernel_bounds ep eu mn kp ku bp ru (analytic_to_kernels ep mn kp ku bounds)

end SparseRank
end Counts
end HD44.Six
