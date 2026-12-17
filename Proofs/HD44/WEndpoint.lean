import HD44.WTransfer
import HD44.WShift
import HD44.RDensityDesign
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill Correction
open Uniform.Cubic (faceWave On signDir contract faceScore)
open Wild45 (W₁ W₂)
open Tilt.Jet (influence)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y : Rows n p} {P : RowLaw p}
variable {C M L G K H B A κ y : ℝ} {q t : ℝ} {f : Score p} {j : Fin p}
variable {ω : Weights p C} {I : Finset (Fin p)} {s θ d : Vec p}

open scoped ContDiff
open Steps Tilt.Jet
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {R g : E × ℝ → ℝ} {z : E × ℝ}
variable {η T : ℝ} {x₀ : Arr p} {D : Rows n p}

variable {wt : Weights p A} {a u : ℝ} {r : Fin p}

variable {W : Weights p C} {b ρ δ α S σ R₀ j₀ L₀ c₀ : ℝ} {F : Mat p}
variable {ν : ProbabilityMeasure ℝ}

open Uniform.Cubic (extendI len pre_meas prefactor posWeight posWeight_meas inversion
  signedTransform signed_exchange signedLow blockTransform outside outside_meas)
variable {g : ℝ} {x : Vec p} {v : I → ℝ}


open Uniform.Cubic (lowDensity density_identity)
variable {R J U τ : ℝ}
open Uniform.Cubic (selectSigns select_abs)

open Uniform.Cubic (scaleB)
variable {V X Z sign r' : ℝ}


open GaussianPair
def CentralBound (η M κ K b ρ T R H : ℝ) : Prop :=
  ∃ Z : ℝ, 0 ≤ Z ∧ ∀ᶠ A : ℝ in atTop,
  ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ q, Location n p q T → lowerChart P n M 4 q η →
      ∀ F : Mat p, Factor P F →
      ∀ W : Weights p (reserveMass A K T), W.w = invoice F q A →
      ∀ Y : Rows n p, good P M 1 δ W Y → ∀ t, padded η t →
      ∀ ν, ν = W₁ ∨ ν = W₂ →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
        CentralAt Y W F q t ν I κ T R H Z

theorem fitted_from_central (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (core : ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop, CentralBound η M κ K b ρ (locationCost η K) R H) :
    SpatialFittedBounds η M κ K b ρ := by
  let T := locationCost η K
  let S := trialS η M K T κ
  have tu : 1 ≤ T := one_location ep K
  have sn : 0 ≤ S := zero_le_one.trans (le_max_left ..)
  have pr : 0 ≤ trialR η M K T κ := zero_le_one.trans (le_max_left ..)
  obtain ⟨R,cr,tr⟩ := (core.and (uniform_tiles mn ep kp ku tu b ρ)).exists
  obtain ⟨H,⟨⟨Z,zn,central⟩,c₀,B,cp,bn,tile⟩,hn⟩ :=
    ((cr.and tr).and (eventually_ge_atTop 0)).exists
  obtain ⟨X,xn,smooth⟩ := smooth_blocks mn kp ku hn η T R b ρ
  obtain ⟨V,vn,τ₁,p₁,mv⟩ := uniform_ref_shift mn ep kp ku tu pr hn R b ρ
  obtain ⟨U,un,levels⟩ := uniform_trial_levels mn ep kp ku tu b ρ
  let A₀ := totalPrice η M K T κ S Z V U + comparisonCost η M T κ (B+X)
  unfold SpatialFittedBounds
  dsimp only
  apply Eventually.frequently
  filter_upwards [central,levels,eventually_ge_atTop A₀,eventually_ge_atTop 1,
    eventually_ge_atTop (uniformPrice η T κ*fittedBase M T κ),
    eventually_ge_atTop (moveBase η M K T κ)] with A ca l₁ ha ap ba bm
  have cap : A₀ ≤ A^2 := ha.trans (le_self_pow₀ ap (by decide))
  apply Eventually.frequently
  filter_upwards [l₁] with J l₂
  apply Eventually.frequently
  filter_upwards [l₂] with L l₃
  apply Eventually.frequently
  filter_upwards [l₃,ca] with δ dist cen
  obtain ⟨τ₂,p₂,base⟩ := cen
  refine ⟨c₀,cp,spatialScale κ R,by unfold spatialScale; positivity,
    frequencyBill R T κ,bill_nn ..,?_⟩
  intro j₀ jp
  obtain ⟨τ₃,p₃,matchT⟩ := tile j₀ jp
  obtain ⟨τ₄,p₄,sm⟩ := smooth j₀ jp
  refine ⟨min τ₁ (min τ₂ (min τ₃ τ₄)),lt_min p₁ (lt_min p₂ (lt_min p₃ p₄)),?_⟩
  intro n p nn pp rate rs P law α ac q loc lo _ F fac W we Y ok
  dsimp only
  intro ν hv
  obtain ⟨r₁,r₂,r₃,r₄⟩ := (show goalRate n p < τ₁ ∧ goalRate n p < τ₂ ∧
      goalRate n p < τ₃ ∧ goalRate n p < τ₄ by simpa only [lt_min_iff] using rate)
  have pa : padded η α := by constructor <;> linarith [ac.1,ac.2]
  have lev := dist n p rs P law α ac q loc lo F fac W we Y ok ν hv
  have one (t sign : ℝ) (pt : padded η t) (hs : |sign| ≤ 1)
      (d : |t-α| ≤ U*√(HD44.budget n 0 W Y)) :
      SpatialTrial ν Y F W q α t A M S T κ sign j₀ (spatialScale κ R) (frequencyBill R T κ) c₀ := by
    intro I ne io
    dsimp only
    intro r side
    have coef := trial_coeff mn ep kp ku law fac loc lo rs ok pt ba ap we
    obtain ⟨ti,cut,shift⟩ := matchT n p r₃ rs P law q loc lo F fac A _ δ ba ap W we Y ok t pt ν hv I ne io
    have blur := sm n p r₄ rs P Y law ok.1 q t loc coef ν hv I ne io c₀
    have var : LocalVariation Y q t ν I F κ R H V :=
      mv n p r₁ P Y law ok.1 F fac q t loc lo rs pt coef ν hv I ne io
    have mid := base n p r₂ rs P law q loc lo F fac W we Y ok t pt ν hv I ne io
    exact ⟨innerBall n I R,central_to_low mn ep kp ku law fac loc lo rs pt pa ok ap bm we
      hv ne io sn hs side (shift r side) cp cut bn xn zn vn un cap ti blur var d mid⟩
  exact ⟨fun pt => one _ 1 pt (by norm_num) lev.1,
    fun pt => one _ (-1) pt (by norm_num) lev.2⟩

end HD44.Six.Counts.SparseRank.Tiles
