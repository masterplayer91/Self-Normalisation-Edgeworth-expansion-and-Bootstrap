import HD44.RDensityDesign
import HD44.RBlockObservedSheetBills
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

/-- Construct both kernels with a spatial density argument. This avoids
any per-sign comparison requiring a componentwise positive tilt. -/
theorem spatial_kernels (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (fit : SpatialFittedBounds η M κ K b ρ)
    (sheets : CorrectionDerivativeBounds η M κ K b ρ)
    (obs : ObservedIntegralBounds η M κ K b ρ) :
    UniformKernelBounds η M κ K b ρ := by
  let T := locationCost η K
  let D := Tilt.Jet.Score.price η T κ
  let S := trialS η M K T κ
  let G := uniformPrice η T κ*fittedBase M T κ
  let R := relativeWindow η M K T κ D (stepSize η)
  have rp : 0 < R := relativeWindow_pos mn ep kp K T _ (stepSize η)
  have lp := limit_pos η M K mn
  have sn : 0 ≤ S := zero_le_one.trans (le_max_left _ _)
  have tr : 0 < trialR η M K T κ := zero_lt_one.trans_le (le_max_left _ _)
  have tu : 1 ≤ T := one_location ep K
  have dn : 1 ≤ D := Tilt.Jet.Score.price_one kp η T
  have fb := one_le_mul_of_one_le_of_one_le dn (fittedBase_one kp (zero_le_one.trans tu) M)
  have an : 0 ≤ 6*(Tilt.Jet.wordFactor*(D*fittedBase M T κ)) := by
    have hh := zero_le_one.trans fb
    unfold Tilt.Jet.wordFactor
    positivity
  obtain ⟨H,bu⟩ := eventually_face_budget η T K M an
  have sp := TrialPoly.shift_pos tu (show 0 ≤ trialCost S M by unfold trialCost slotC; positivity)
  refine ⟨S,sn,(fit.and_eventually (sheets.and ((eventually_ge_atTop G).and
    ((eventually_ge_atTop (1:ℝ)).and bu)))).mono ?_⟩
  rintro A ⟨ha,⟨U,un,V,hv⟩,ba,ap,ca⟩
  refine (ha.and_eventually ((eventually_ge_atTop (2*reserveMass A K T+1)).and
    (Correction.tuning ep (le_refl (1:ℝ)) M K 1 1))).mono ?_
  rintro J ⟨hj,jl,tj⟩
  refine (eventually_ge_atTop (massPrice M (2*baseHorizontal η M K T κ U))).frequently.mono ?_
  intro Z zu
  refine ⟨shiftMass ((1+4*M)^4) (baseLine η M K T κ V),
    (hj.and_eventually ((eventually_ge_atTop (fee M K T κ)).and tj)).mono ?_⟩
  rintro L ⟨hl,fl,tl⟩
  have short : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ ≤ TrialPoly.shiftLimit T (trialCost S M) := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds sp)] with δ hδ
    exact le_of_lt hδ
  refine (hl.and_eventually (hv.and (tl.and short))).mono ?_
  rintro δ ⟨⟨c₀,cp,L₀,ln,G₀,gn,hf⟩,⟨τs,ps,hs⟩,ts,ds⟩
  obtain ⟨j₀,jp,ν,vp,red⟩ := Tiles.kernel_of_low mn kp tr cp ln ku.le gn tu
    (div_pos (TrialPoly.level_pos tu) (by norm_num : (0:ℝ)<4))
  obtain ⟨τf,fp,hh⟩ := hf j₀ jp
  refine (obs.and_eventually ca).mono ?_
  rintro B ⟨⟨τo,op,ho⟩,costs⟩
  obtain ⟨u,up,hu⟩ := Metric.mem_nhds_iff.mp (central_room ep B K T)
  refine ⟨min (min (min τs τo) (min τf (min R (Mill.limit η M K)))) (min u ν),
    lt_min (lt_min (lt_min ps op) (lt_min fp (lt_min rp lp))) (lt_min up vp),?_⟩
  intro n p hn hp rate rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨r₀,r₆⟩ := lt_min_iff.mp rate
  obtain ⟨a₁,a₂⟩ := lt_min_iff.mp r₀
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp a₁
  obtain ⟨r₃,a₃⟩ := lt_min_iff.mp a₂
  obtain ⟨r₄,r₅⟩ := lt_min_iff.mp a₃
  obtain ⟨ru,rν⟩ := lt_min_iff.mp r₆
  have mem : goalRate n p ∈ Metric.ball (0:ℝ) u := by
    rwa [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos goal_pos]
  obtain ⟨org,line⟩ := hs n p r₁ rs P law a ac q loc lo pos F fac ω eq
  have ker := ho n p r₂ rs P law a ac q loc lo pos F fac
  have cmp := hh n p r₃ rs P law a ac q loc lo pos F fac ω eq
  obtain ⟨ch,lnc⟩ := chart_reduction (b:=b) (ρ:=ρ) ep mn kp ku
    T U V un n p P law F fac a ac q loc pos r₄ A ba ap δ ω eq org line
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  have r := regime mn kp (lt_min_iff.mp rs).1
  have tiny := (window_bills mn ep (step_pos ep) r₄).2.1
  exact ⟨spatial_design red rν mn kp ku law fac loc lo rs r₅ ts.constants ac ap le_rfl dn fb
      costs ba ds eq jl fl cmp,
    concrete_population mn ep kp ku law fac loc rs pos r₄ dn fb costs (hu mem).1 ac
      ⟨⟨_,ch,zu⟩,population_derivatives ep kp ku law fac loc pos r (hu mem).1 pa le_rfl,
      chart_derivatives mn ep kp ku law loc pos tiny rs pa le_rfl,lnc,ker⟩⟩

/-- Conditional. These three analytic estimates are open. -/
theorem target_of_spatial_bounds (ep : 0 < η) (eu : η < 1/2) (mn : 0 ≤ M)
    (kp : 0 < κ) (ku : 0 < K) (bp : 0 < b) (ru : ρ < 1)
    (fit : SpatialFittedBounds η M κ K b ρ)
    (sheets : CorrectionDerivativeBounds η M κ K b ρ)
    (obs : ObservedIntegralBounds η M κ K b ρ) :
    HD44.Target η M κ K b ρ :=
  target_of_kernel_bounds ep eu mn kp ku bp ru (spatial_kernels ep mn kp ku fit sheets obs)

end SparseRank
end Counts
end HD44.Six
