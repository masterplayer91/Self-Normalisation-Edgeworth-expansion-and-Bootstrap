import HD44.WXPoint
import HD44.WXEnvelope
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


def ModelEstimate (η M κ K b ρ T R H Z τ : ℝ) : Prop :=
  ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    goalRate n p < window η M K T κ →
    ∀ P : RowLaw p, Laws P M κ K b ρ →
    ∀ q, Location n p q T → lowerChart P n M 4 q η →
    ∀ F : Mat p, Factor P F →
    ∀ A C δ : ℝ, uniformPrice η T κ*fittedBase M T κ ≤ A → 1 ≤ A →
    ∀ W : Weights p C, W.w = invoice F q A →
    ∀ Y : Rows n p, good P M 1 δ W Y → ∀ t, padded η t →
    ∀ ν, ν = W₁ ∨ ν = W₂ →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      |evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t) -
        symbolMass n I (boundAt (trim Y) q t) R H (modelWave Y q t ν I κ)| ≤
          BlockCost F q I (colSum Y W I) Z

/-- Uniform mixed Taylor error after multiplication by the actual fitted
polynomial coefficients. No smallness assumption on the marked columns. -/
theorem fitted_model_estimate (ep : 0 < η) (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (hn : 0 ≤ H) (R b ρ : ℝ) :
    ∃ Z : ℝ, 0 ≤ Z ∧ ∃ τ : ℝ, 0 < τ ∧ ModelEstimate η M κ K b ρ T R H Z τ := by
  let L := spatialScale κ R
  have ln : 0 ≤ L := by unfold L spatialScale; positivity
  let D := rowPrice M L H
  have dp : 1 ≤ D := rowPrice_one ..
  let B := markedFacePrice η T K (uniformPrice η T κ) M κ
  have bn : 0 ≤ B := markedFacePrice_nn ep tu K _ M κ
  obtain ⟨A,g,an,gp,τ,tp,noise⟩ := uniform_even_noise mn kp ku.le ln hn
  let X := markedPrice D A
  have xn : 0 ≤ X := (markedPrice_pos dp A).le
  let J := contractPrice L H B X
  have jn : 0 ≤ J := contractPrice_nn xn L H B
  let h := min g (κ/4)
  have hp : 0 < h := lt_min gp (by positivity)
  refine ⟨symbolCost η M T κ J h,symbolCost_nn η M kp tu jn h,
    min τ (Mill.limit η M K),lt_min tp (Mill.limit_pos _ _ _ mn),?_⟩
  intro n p _ _ rate rs P law q loc lo F fac A₀ C δ ba ap W we Y ok t pa ν hv I ne io
  obtain ⟨r₁,r₂⟩ := lt_min_iff.mp rate
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have reg := reg_of_limit mn ep law.std r₂ ok.1
  have inc := fitted_incidence mn ep kp ku law fac loc lo rs pa ok ba ap we I
  refine symbol_reconstruction mn ep kp ku law fac loc lo rs pa ok.1 ne io hv hn jn hp
    (modelWave Y q t ν I κ) (modelWave_meas Y q t ν I κ) ?_
  intro u x hx v fv
  let s := selectSigns I u
  let θ := canonicalTilt Y I s κ x
  have ss : ∀ j,|s j| = 1 := select_abs I u
  obtain ⟨ht,th,up⟩ := canonicalTilt_spec mn kp law rg cl io (fun j _ => ss j) x
  have room : ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) := up.trans (ball_room κ hx)
  refine contract_point (g:=h) ne ln hn bn xn inc u x v fv ht th room ?_
  intro l _ f hf
  let j := MarkLF.place faceLabels f
  obtain ⟨d,pu,ax,vy,h₃,h₆,hu⟩ := row_envelope reg ne ln hn ht room ss fv j hf W
  have ampBound := amp_damping mn kp law rg cl io u ht th v (min_le_right g (κ/4))
  have ev := noise n p r₁ P Y law.std law.spec ok.1 ν hv I ne io θ s ht room ss v fv _ j hf
  refine local_word hv j ne dp an pu ax vy h₃ h₆ hu ampBound (ev.trans ?_)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg an _)
  exact exp_le_exp.mpr (sub_le_sub_left
    (mul_le_mul_of_nonneg_right (min_le_left g (κ/4)) (sq_nonneg _)) _)

end HD44.Six.Counts.SparseRank.Tiles
