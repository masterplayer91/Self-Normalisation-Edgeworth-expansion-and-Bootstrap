import HD44.WEndpoint
import HD44.WLargeCore
import HD44.WLargeJet
import HD44.WBaseSum
import HD44.WBaseFreq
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

def baseMass (Y : Rows n p) (q t : ℝ) (I : Finset (Fin p)) (κ R H : ℝ) :=
  ∑ u : I → Bool, ∫ x in Uniform.Cubic.orthant I (boundAt (trim Y) q t) ∩ innerBall n I R,
    truncBase Y I κ H u x

def correctionError (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (κ R H : ℝ) :=
  evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t) -
    baseMass Y q t I κ R H - fitJet Y q t (Wild45.raw ν 4) I

theorem gaussian_diagonal (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (T b ρ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∀ {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p} {Y : Rows n p} {q t : ℝ}
      {I : Finset (Fin p)}, Laws P M κ K b ρ → Location n p q T →
      lowerChart P n M 4 q η → goalRate n p < window η M K T κ →
      Mill.design P M Y → padded η t → I.Nonempty → I.card ≤ order n p →
      |baseMass Y q t I κ R H - diagonal n (trim Y) q t I| ≤
        3*exp (-blockExponent n p I.card T κ)/16 := by
  obtain ⟨R₀,_,base⟩ := base_sum kp ku T
  filter_upwards [eventually_ge_atTop R₀] with R rr
  filter_upwards [base_freq_eventually κ R T] with H h
  intro n p _ _ P Y q t I law loc lo rs des pt ne io
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small des mn (by norm_num : (1:ℝ) ≤ 4)
  have cen := Tilt.fitted_central mn ep kp ku law loc lo rs des pt
  have bs := base n p mn law rg des cen ne io R rr
  have bf := base_freq_tail mn kp law rg cl io ne h.1 h.2 (boundAt (trim Y) q t)
  rw [abs_sub_comm] at bf
  unfold baseMass
  exact (abs_sub_le _ _ _).trans ((add_le_add bf bs).trans_eq (by ring))

theorem large_block (ne : I.Nonempty) (bn : 0 ≤ B) (_dn : 0 ≤ V) (floor : 1 ≤ V^I.card * colSum Y W I)
    (u : |evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t)| ≤
      B^I.card * joint (table F q) I)
    (v : |fittedApprox ν Y q t t I| ≤ X^I.card * joint (table F q) I) (xn : 0 ≤ X) :
    |unshiftedError Y q t ν I κ R H| ≤ BlockCost F q I (colSum Y W I) ((B+X)*V) := by
  have j := joint_nn (table_nn F q) I
  refine (abs_sub ..).trans ((add_le_add u v).trans ?_)
  rw [BlockCost,←add_mul,mul_pow,mul_assoc ((B+X)^I.card)]
  exact mul_le_mul_of_nonneg_right ((pow_add_pow_le bn xn ne.card_pos.ne').trans
    (le_mul_of_one_le_right (by positivity) floor)) j

def SmallCorrection (η M κ K b ρ T R H : ℝ) : Prop :=
  ∃ V Z : ℝ, 1 ≤ V ∧ 0 ≤ Z ∧ ∀ᶠ A : ℝ in atTop,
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
        V^I.card * colSum Y W I < 1 →
        |correctionError Y q t ν I κ R H| ≤
          BlockCost F q I (colSum Y W I) Z + exp (-blockExponent n p I.card T κ)/16

theorem central_of_small (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T)
    (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop, SmallCorrection η M κ K b ρ T R H) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop, CentralBound η M κ K b ρ T R H := by
  filter_upwards [h,gaussian_diagonal ep mn kp ku T b ρ] with R hc gc
  filter_upwards [hc,gc,eventually_ge_atTop 0] with H small base hn
  obtain ⟨V,Z,vo,zn,ready⟩ := small
  obtain ⟨B,bn,τ₀,pp,env⟩ := uniform_large_core mn ep kp ku tu hn R b ρ
  let X := largePrice η M K T κ
  have xn : 0 ≤ X := zero_le_one.trans (largePrice_one ..)
  have vn := zero_le_one.trans vo
  let D := (B+X)*V
  have dn : 0 ≤ D := by unfold D; positivity
  refine ⟨max Z D,zn.trans (le_max_left ..),?_⟩
  filter_upwards [ready,eventually_ge_atTop (uniformPrice η T κ*fittedBase M T κ),
    eventually_ge_atTop 1] with A data ba ap
  filter_upwards [data] with δ bound
  obtain ⟨τ₁,pt,bnd⟩ := bound
  refine ⟨min τ₀ τ₁,lt_min pp pt,?_⟩
  intro n p _ _ rate rs P law q loc lo F fac W we Y ok t pa ν hv I ne io
  obtain ⟨r₀,r₁⟩ := lt_min_iff.mp rate
  have mono {x : ℝ} (hx : 0 ≤ x) (xm : x ≤ max Z D) :
      BlockCost F q I (colSum Y W I) x ≤ BlockCost F q I (colSum Y W I) (max Z D) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx xm _) (colSum_nn ..))
      (joint_nn (table_nn _ _) _)
  unfold CentralAt
  rcases lt_or_ge (V^I.card*colSum Y W I) 1 with xs|xl
  · have g := base law loc lo rs ok.1 pa ne io
    have f := bnd n p r₁ rs P law q loc lo F fac W we Y ok t pa ν hv I ne io xs
    have eq : unshiftedError Y q t ν I κ R H =
        correctionError Y q t ν I κ R H + (baseMass Y q t I κ R H - diagonal n (trim Y) q t I) := by
      unfold unshiftedError correctionError fittedApprox addJet
      ring
    rw [eq]
    refine (abs_add_le ..).trans ((add_le_add f g).trans ?_)
    linarith only [mono zn (le_max_left ..)]
  · have f := env n p r₀ rs P law q loc lo F fac A _ δ ba ap W we Y ok t pa ν hv I ne io
    have g := large_jet mn ep kp ku law fac loc lo rs ok.1 pa hv ne io
    exact (large_block ne bn vn xl f g xn).trans
      ((mono dn (le_max_right ..)).trans (le_add_of_nonneg_right (by positivity)))

theorem fitted_of_small (ep : 0 < η) (_eu : η < 1/2) (mn : 0 ≤ M) (kp : 0 < κ)
    (ku : 0 < K) (_bp : 0 < b) (_ru : ρ < 1)
    (h : ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      SmallCorrection η M κ K b ρ (locationCost η K) R H) :
    SpatialFittedBounds η M κ K b ρ :=
  fitted_from_central ep mn kp ku (central_of_small ep mn kp ku (one_location ep K) h)

end HD44.Six.Counts.SparseRank.Tiles
