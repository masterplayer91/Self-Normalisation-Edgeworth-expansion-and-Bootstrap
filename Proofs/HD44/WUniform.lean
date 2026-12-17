import HD44.WPoint
import HD44.WDecay
import HD44.WTail
import HD44.WCoeff
import HD44.WScale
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
set_option maxHeartbeats 650000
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


def OnTile (Y : Rows n p) (W : Weights p C) (q t : ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (κ σ c₀ R H T B : ℝ) : Prop :=
  (∀ u, ∀ y : Vec p, (∫ x in Uniform.Cubic.orthant I y \ innerBall n I R,
    |fittedDensity Y (labels p) (coefficients n (chart Y q t)) ν I σ u x|) ≤
      exp (-ballLoss 0 T κ*((I.card:ℝ)*Dsize n p))) ∧
  ∀ u, ∀ z ∈ innerBall n I R,
    ∃ θ : Vec p, On θ I ∧ ∑ j, θ j^2 ≤ spatialScale κ R*((I.card:ℝ)*Dsize n p) ∧
      0 ≤ ∑ j,θ j*extendI I z j ∧
      exp (-frequencyBill R T κ*((I.card:ℝ)*Dsize n p)) +
        ‖lowDensity Y (labels p) (coefficients n (chart Y q t)) (selectSigns I u)
          θ (extendI I z) ν I σ c₀ - (refWave Y q t ν I κ σ c₀ H u z : ℂ)‖ ≤
      spatialError n I (ballLoss R T κ) B (colSum Y W I) (gaussEnvelope Y I κ) u z

/-- All tail and Fourier remainder estimates are available simultaneously
on both sides of the fitted trial. The constants precede the smoothing index. -/
theorem uniform_tiles (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (tu : 1 ≤ T) (b ρ : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ H : ℝ in atTop,
      ∃ c₀ B : ℝ, 0 < c₀ ∧ 0 ≤ B ∧
      ∀ j₀ : ℝ, 1 ≤ j₀ → ∃ τ : ℝ, 0 < τ ∧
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
          let σ := Uniform.Cubic.scaleB n p I.card j₀ q
          OnTile Y W q t ν I κ σ c₀ R H T B ∧
          goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹ ∧
          ∀ r : ℝ, r = 2*blurWidth n p I.card q ∨ r = -(2*blurWidth n p I.card q) →
            |r| *q ≤ 1 := by
  have pr : 0 < trialR η M K T κ := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨R₁,_,τ₁,p₁,tail⟩ := fitted_tail mn kp ku.le pr (ballLoss 0 T κ)
  filter_upwards [eventually_ge_atTop R₁] with R rr
  let L := spatialScale κ R
  have ln : 0 ≤ L := by unfold L spatialScale; positivity
  let Q := frequencyBill R T κ
  have qn : 0 ≤ Q := bill_nn ..
  have nn : 0 ≤ Q+L+(2*√Real.pi+2) := by positivity
  obtain ⟨H₁,hp,c₀,cp,τ₂,p₂,dec⟩ := uniform_decay mn kp ku.le ln pr.le nn
  filter_upwards [eventually_ge_atTop H₁] with H hh
  have hn := (zero_le_one.trans hp).trans hh
  have gn : 0 ≤ H^2+L+1+Q := by positivity
  obtain ⟨A₁,g,gp,τ₃,p₃,ctl⟩ :=
    paid_face_control mn ep kp ku tu ln gn hn (uniformPrice η T κ)
  refine ⟨c₀,ballFactor M A₁ (exp L) g,cp,ball_factor_nn M A₁ (exp_pos _).le g,?_⟩
  intro j₀ jp
  obtain ⟨τ₄,p₄,sc⟩ := trial_scale T jp
  refine ⟨min τ₁ (min τ₂ (min τ₃ (min τ₄
    (min ((exp (√(Real.pi / min g 1)) ^ 2)⁻¹) ((exp (H/c₀+1) ^ 2)⁻¹))))),
    lt_min p₁ (lt_min p₂ (lt_min p₃ (lt_min p₄ (lt_min (by positivity) (by positivity))))),?_⟩
  intro n p h₁ h₂ rate rs P law q loc lo F fac A C δ ba ap W we Y ok t pa ν hv I ne io
  simp only [lt_min_iff] at rate
  obtain ⟨r₁,r₂,r₃,r₄,small,cut⟩ := rate
  obtain ⟨sp,su,sl,sq,shift⟩ := sc n p r₄ q loc I ne io
  have ca := trial_coeff mn ep kp ku law fac loc lo rs ok pa ba ap we
  refine ⟨⟨fun u => (tail n p r₁ P Y law.std law.spec ok.1 ν hv I ne io _ sp su sl
    _ (labels p) _ ca u R rr).2,?_⟩,cut,shift⟩
  refine point_transfer (R:=R) (c₀:=c₀) (L:=L) (G:=H^2+L+1+Q) ctl gp r₃ mn ep kp ku law fac loc lo rs pa ok ba ap we hv ne io
    sp su sl sq small rfl le_rfl hn ?_
  intro θ d s ot up od un ss y yl yu
  have yl' : H₁*√(I.card:ℝ)*√(Dsize n p) < y := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh
    (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).trans_lt yl
  exact dec n p r₂ P Y law.std law.spec ok.1 ν hv I ne io θ d s ot up od un ss y yl' yu q t ca

end HD44.Six.Counts.SparseRank.Tiles
