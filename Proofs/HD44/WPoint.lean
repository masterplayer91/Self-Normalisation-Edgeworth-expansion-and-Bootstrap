import HD44.WGap
import HD44.WCharge
import HD44.WLowReal
import HD44.WInnerTilt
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


def refWave (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p))
    (κ σ c₀ H : ℝ) (u : I → Bool) (x : I → ℝ) :=
  (innerDensity Y q t (selectSigns I u) (canonicalTilt Y I (selectSigns I u) κ x)
    (extendI I x) ν I σ c₀ H).re

def gaussEnvelope (Y : Rows n p) (I : Finset (Fin p)) (κ : ℝ) (u : I → Bool) (x : I → ℝ) :=
  exp (-(∑ i, canonicalTilt Y I (selectSigns I u) κ x i * extendI I x i)/2)

def colSum (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) :=
  HD44.budget n 0 W Y + ∑ j ∈ I,columnCost Y j

theorem colSum_nn (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p)) :
    0 ≤ colSum Y W I :=
  add_nonneg (HD44.budget_pos le_rfl _ _).le (sum_nonneg fun j _ => cc_nn Y j)

def spatialScale (κ R : ℝ) := (2/κ)^2*R^2

def frequencyBill (R T κ : ℝ) := ballLoss R T κ+2

theorem bill_nn (R T κ : ℝ) : 0 ≤ frequencyBill R T κ :=
  add_nonneg (ballLoss_nn ..) (by norm_num)

theorem point_transfer
    (ctl : FaceControl M κ K L G H (markedFacePrice η T K (uniformPrice η T κ) M κ) A g τ)
    (gp : 0 < g) (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ W Y)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ B) (ap : 1 ≤ B) (we : W.w = invoice F q B)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (sp : 0 < σ) (su : σ ≤ 1) (sl : 1 ≤ σ*(n:ℝ)^2)
    (sq : σ^2*((I.card:ℝ)*Dsize n p) ≤ 1)
    (small : goalRate n p < (exp (√(Real.pi / min g 1)) ^ 2)⁻¹)
    (leq : spatialScale κ R = L) (pay : H^2 + L + 1 + frequencyBill R T κ ≤ G)
    (hn : 0 ≤ H)
    (decay : ∀ θ d s : Vec p, On θ I → ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) →
      On d I → ∑ j,d j^2 = 1 → (∀ j,|s j| = 1) → ∀ y : ℝ,
      H*√(I.card:ℝ)*√(Dsize n p) < y → y < c₀*√(I.card:ℝ)*(√(Dsize n p))^3 →
      ‖faceWave Y (labels p) (coefficients n (chart Y q t)) s θ d y ν‖ ≤
        exp (-(frequencyBill R T κ+L+(2*√Real.pi+2))*((I.card:ℝ)*Dsize n p)))
    (u : I → Bool) (z : I → ℝ) (hz : z ∈ innerBall n I R) :
    ∃ θ : Vec p, On θ I ∧ ∑ j,θ j^2 ≤ L*((I.card:ℝ)*Dsize n p) ∧
      0 ≤ ∑ j,θ j*extendI I z j ∧
      exp (-frequencyBill R T κ*((I.card:ℝ)*Dsize n p)) +
        ‖lowDensity Y (labels p) (coefficients n (chart Y q t)) (selectSigns I u)
          θ (extendI I z) ν I σ c₀ - (refWave Y q t ν I κ σ c₀ H u z : ℂ)‖ ≤
      spatialError n I (ballLoss R T κ) (ballFactor M A (exp L) g) (colSum Y W I)
        (gaussEnvelope Y I κ) u z := by
  have ln : 0 ≤ L := by rw [← leq,spatialScale]; positivity
  have room := ball_room κ hz
  change _ ≤ spatialScale κ R * _ at room
  rw [leq] at room
  obtain ⟨θ,ht,th,up,nn,de⟩ := canonical_price ctl gp rate mn ep kp ku law fac loc lo rs
    pa ok ba ap we hv ne io (select_abs I u) sp sq small ln pay c₀ z room
  have rg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed rg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  have eq := canonicalTilt_unique mn kp law rg cl io (fun i _ => select_abs I u i) ht th
  have gap := gap_integral nn up sp su sl hn
    (fun d hd un => decay θ d _ ht up hd un (select_abs I u))
  refine ⟨θ,ht,up,nn,?_⟩
  unfold refWave spatialError gaussEnvelope
  rw [← eq]
  have re (r h : ℂ) (e : (r.re:ℂ) = r) : ‖r-(h.re:ℂ)‖ ≤ ‖r-h‖ := by
    conv_lhs => arg 1; lhs; rw [←e]
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,←Complex.sub_re]
    exact Complex.abs_re_le_norm _
  refine (add_le_add le_rfl ((re _ _ (low_real ..)).trans de)).trans ?_
  have pi : 1 ≤ (2*Real.pi)^I.card := one_le_pow₀ (by linarith [Real.two_le_pi])
  have bn := ball_factor_nn M A (exp_pos L).le g
  have vn := colSum_nn Y W I
  unfold spatialBudget allowanceAt
  unfold colSum at vn ⊢
  have pay' := three_fees (n:=n) ne (ballLoss R T κ)
  unfold frequencyBill at *
  refine (add_le_add le_rfl (div_le_self (add_nonneg
    (add_nonneg (exp_pos _).le (mul_nonneg (mul_nonneg (pow_nonneg bn _) vn) (exp_pos _).le))
    (norm_nonneg _)) pi)).trans ?_
  unfold gapDensity at gap
  linarith only [pay',gap]

end HD44.Six.Counts.SparseRank.Tiles
