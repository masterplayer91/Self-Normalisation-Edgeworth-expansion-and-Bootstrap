import HD44.WYTarget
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

def fullApprox (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ) (κ : ℝ) :
    Sheet p := fun I =>
  diagonal n (trim Y) q t I + fullCorrection Y q t (Wild45.raw ν 4) I κ

/-- Unconditional fitted comparison at an arbitrary padded level. The
reference here is the explicit full Gaussian polynomial integral. -/
theorem fitted_full_low (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (b ρ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ _H : ℝ in atTop, ∃ c₀ : ℝ, 0 < c₀ ∧
    ∀ᶠ A : ℝ in atTop, ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      goalRate n p < window η M K T κ →
      ∀ P : RowLaw p, Laws P M κ K b ρ →
      ∀ q, Location n p q T → lowerChart P n M 4 q η →
      ∀ F : Mat p, Factor P F →
      ∀ C δ : ℝ, ∀ W : Weights p C, W.w = invoice F q A →
      ∀ Y : Rows n p, good P M 1 δ W Y → ∀ t, padded η t →
      ∀ ν, ν = W₁ ∨ ν = W₂ → ∀ sign : ℝ, |sign| ≤ 1 →
      SpatialLow Y (labels p) (coefficients n (chart Y q t))
        (center Y W q t (trialS η M K T κ) M sign) ν F q A T κ
        (HD44.budget n 0 W Y) (columnCost Y) (fullApprox Y q t ν κ)
        j₀ (spatialScale κ R) (frequencyBill R T κ) c₀ := by
  let S := trialS η M K T κ
  have sn : 0 ≤ S := zero_le_one.trans (le_max_left ..)
  have pr : 0 ≤ trialR η M K T κ := zero_le_one.trans (le_max_left ..)
  filter_upwards [uniform_tiles mn ep kp ku tu b ρ,gaussian_diagonal ep mn kp ku T b ρ,
    full_truncation ep mn kp ku T b ρ] with R tr gr fr
  filter_upwards [tr,gr,fr,eventually_ge_atTop 0] with H th base ft hn
  obtain ⟨τ₅,p₅,close⟩ := ft
  obtain ⟨c₀,B,cp,bn,tile⟩ := th
  obtain ⟨Z,zn,τ₂,p₂,modl⟩ := fitted_model_estimate ep mn kp ku tu hn R b ρ
  obtain ⟨X,xn,smooth⟩ := smooth_blocks mn kp ku hn η T R b ρ
  obtain ⟨V,vn,τ₁,p₁,mv⟩ := uniform_ref_shift mn ep kp ku tu pr hn R b ρ
  let J := 2*(V*shiftSize S M)
  have jn : 0 ≤ J := mul_nonneg (by norm_num) (mul_nonneg vn (shiftSize_nn sn M))
  let A₀ := J + Z + comparisonCost η M T κ (B+X)
  refine ⟨c₀,cp,?_⟩
  filter_upwards [eventually_ge_atTop A₀,eventually_ge_atTop 1,
    eventually_ge_atTop (uniformPrice η T κ*fittedBase M T κ)] with A ha ap ba
  have cap : A₀ ≤ A^2 := ha.trans (le_self_pow₀ ap (by decide))
  intro j₀ jp
  obtain ⟨τ₃,p₃,matchT⟩ := tile j₀ jp
  obtain ⟨τ₄,p₄,sm⟩ := smooth j₀ jp
  refine ⟨min τ₁ (min τ₂ (min τ₃ (min τ₄ τ₅))),lt_min p₁ (lt_min p₂ (lt_min p₃ (lt_min p₄ p₅))),?_⟩
  intro n p nn pp rate rs P law q loc lo F fac C δ W we Y ok t pt ν hv s hs I ne io
  dsimp only
  intro r side
  simp only [lt_min_iff] at rate
  obtain ⟨r₁,r₂,r₃,r₄,r₅⟩ := rate
  have coef := trial_coeff mn ep kp ku law fac loc lo rs ok pt ba ap we
  obtain ⟨ti,cut,shift⟩ := matchT n p r₃ rs P law q loc lo F fac A C δ ba ap W we Y ok t pt ν hv I ne io
  have blur := sm n p r₄ rs P Y law ok.1 q t loc coef ν hv I ne io c₀
  have var : LocalVariation Y q t ν I F κ R H V :=
    mv n p r₁ P Y law ok.1 F fac q t loc lo rs pt coef ν hv I ne io
  have mid := modl n p r₂ rs P law q loc lo F fac A C δ ba ap W we Y ok t pt ν hv I ne io
  have sh := shift_transfer mn kp law loc rs ok hv ne io sn hs side (shift r side) cp cut vn var
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have eq := gaussian_correction mn kp law rg cl io q t ν R H
  have diag := base law loc lo rs ok.1 pt ne io
  refine ⟨innerBall n I R,local_fitted mn ep kp ku law fac loc lo rs pt ok hv ne io sn hs
    (shift r side) cp cut bn xn (add_nonneg jn zn) cap ti blur ?_⟩
  have e := close n p r₅ rs P law q loc lo F fac A C δ ba ap W we Y ok t pt ν hv I ne io
  rw [←eq] at e
  unfold fullApprox
  have alg (a b c d e f : ℝ) : a - (d+f) = (a-b) + (b-c) + ((c-e-f)+(e-d)) := by ring
  rw [alg _ (evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t)) (symbolMass n I (boundAt (trim Y) q t) R H
    (modelWave Y q t ν I κ)) _ (baseMass Y q t I κ R H)]
  refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add sh mid))
    ((abs_add_le ..).trans (add_le_add e diag))).trans ?_)
  exact add_le_add (block_add ne (colSum_nn ..) jn zn le_rfl)
    (by linarith only [exp_pos (-blockExponent n p I.card T κ)])

end HD44.Six.Counts.SparseRank.Tiles
