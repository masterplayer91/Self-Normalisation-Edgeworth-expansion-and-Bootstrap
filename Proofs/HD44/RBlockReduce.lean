import HD44.RBlockInputs
import HD44.RBlockObserved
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

open TrialPoly (outerPrice uniformPrice)

def baseHorizontal (η M K T κ U : ℝ) :=
  horizontalPrice η T (outerPrice η M K T κ * √T + (1+T*U))

def baseLine (η M K T κ V : ℝ) :=
  linePrice η T (outerPrice η M K T κ + (1+V))

def ChartReduction (η M κ K b ρ : ℝ) :=
  ∀ T : ℝ,∀ U V : ℝ, 0 ≤ U →
  ∀ (n p : ℕ) [NeZero n] [NeZero p], ∀ P : RowLaw p, Laws P M κ K b ρ →
  ∀ F : Mat p, Factor P F → ∀ a ∈ Set.Icc η (1-η),∀ q, Location n p q T →
    located p q η (stepSize η) K →
    goalRate n p < relativeWindow η M K T κ (Tilt.Jet.Score.price η T κ) (stepSize η) →
    ∀ A : ℝ, uniformPrice η T κ*fittedBase M T κ ≤ A → 1 ≤ A →
      ∀ (δ : ℝ) (ω : Weights p (reserveMass A K T)), ω.w = invoice F q A →
        OriginSheets P n q a U → LineSheets P n M q a δ ω V →
        Horizontal P n q a η T (baseHorizontal η M K T κ U) ∧
        LineCost P n M q a η T δ ω (baseLine η M K T κ V)

/-- The cutoffs for the three separate estimates may be different.
Only the row law and the original numerical parameters are shared. -/
theorem separate_remaining (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (red : ChartReduction η M κ K b ρ)
    (fit : FittedIntegralBounds η M κ K b ρ)
    (obs : ObservedIntegralBounds η M κ K b ρ)
    (sheets : CorrectionDerivativeBounds η M κ K b ρ) :
    RemainingBounds η M κ K b ρ := by
  let T := locationCost η K
  let G := uniformPrice η T κ*fittedBase M T κ
  let R := relativeWindow η M K T κ (Tilt.Jet.Score.price η T κ) (stepSize η)
  have rp : 0 < R := relativeWindow_pos mn ep kp K T _ (stepSize η)
  have lp := limit_pos η M K mn
  have sn : 0 ≤ trialS η M K T κ := zero_le_one.trans (le_max_left _ _)
  have tr : 0 < trialR η M K T κ := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨_,sn,(fit.and_eventually (sheets.and ((eventually_ge_atTop G).and
    (eventually_ge_atTop (1:ℝ))))).mono ?_⟩
  rintro A ⟨ha,⟨U,un,V,hv⟩,ba,ap⟩
  refine ha.mono ?_
  intro J hj
  refine (eventually_ge_atTop (massPrice M (2*baseHorizontal η M K T κ U))).frequently.mono ?_
  intro Z zu
  refine ⟨baseLine η M K T κ V,hj.mono ?_⟩
  intro L hl
  refine (hl.and_eventually hv).mono ?_
  rintro δ ⟨⟨c₀,cp,L₀,ln,hf⟩,τs,sp,hs⟩
  refine obs.mono ?_
  rintro B ⟨τo,op,ho⟩
  refine ⟨_,tr,c₀,cp,L₀,ln,?_⟩
  intro j₀ jp
  obtain ⟨τf,fp,hh⟩ := hf j₀ jp
  refine ⟨min (min τs τo) (min τf (min R (Mill.limit η M K))),
    lt_min (lt_min sp op) (lt_min fp (lt_min rp lp)),?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨a₁,a₂⟩ := lt_min_iff.mp rate
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp a₁
  obtain ⟨r₃,a₃⟩ := lt_min_iff.mp a₂
  obtain ⟨r₄,r₅⟩ := lt_min_iff.mp a₃
  obtain ⟨org,line⟩ := hs n p r₁ rs P law a ac q loc lo pos F fac ω eq
  have ker := ho n p r₂ rs P law a ac q loc lo pos F fac
  have cmp := hh n p r₃ rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨ch,lnc⟩ := red T U V un n p P law F fac a ac q loc pos r₄ A ba ap δ ω eq org line
  exact ⟨trial_of_comparisons mn ep kp ku law fac loc lo rs r₅ ba ap eq cmp,
    ⟨_,ch,zu⟩,lnc,ker⟩

end SparseRank
end Counts
end HD44.Six
