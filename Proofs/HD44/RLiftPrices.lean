import HD44.RLiftPricesCore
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

/-- Remove the price, calibration, and room conditions. They can be imposed
by intersecting the corresponding frequent choices with eventual conditions. -/
theorem analytic_for_bounds (ep : 0 < η) (kp : 0 < κ) (dn : 1 ≤ D)
    (h : UniformAnalyticFor η M κ K b ρ D) : UniformAnalyticBounds η M κ K b ρ := by
  let T := locationCost η K
  obtain ⟨S,sn,rest⟩ := h
  have tu : 1 ≤ T := one_location ep K
  have fb := one_le_mul_of_one_le_of_one_le dn (fittedBase_one kp (zero_le_one.trans tu) M)
  have an : 0 ≤ 6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ)) := by
    have hh := zero_le_one.trans fb
    unfold Tilt.Jet.wordFactor
    positivity
  obtain ⟨U,bu⟩ := eventually_face_budget η T K M an
  have sp := TrialPoly.shift_pos tu (show 0 ≤ trialCost S M by unfold trialCost slotC; positivity)
  refine ⟨S,sn,(rest.and_eventually ((eventually_ge_atTop (1:ℝ)).and bu)).mono ?_⟩
  rintro A ⟨ha,ap,ca⟩
  refine (ha.and_eventually ((eventually_ge_atTop (2*reserveMass A K T+1)).and
    (Correction.tuning ep (le_refl (1:ℝ)) M K 1 1))).mono ?_
  rintro J ⟨hj,jl,tj⟩
  refine hj.mono ?_
  rintro Z ⟨H,hz⟩
  refine ⟨H,(hz.and_eventually ((eventually_ge_atTop (fee M K T κ)).and tj)).mono ?_⟩
  rintro L ⟨hl,fl,tl⟩
  have short : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ TrialPoly.shiftLimit T (trialCost S M) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds sp)] with δ hδ
    exact le_of_lt hδ
  refine (hl.and_eventually (tl.and short)).mono ?_
  rintro δ ⟨hd,t,ds⟩
  refine (hd.and_eventually ca).mono ?_
  rintro B ⟨hb,bud⟩
  exact ⟨ap,jl,fl,t.constants,ds,D,U,dn,fb,bud,hb⟩

end SparseRank
end Counts
end HD44.Six
