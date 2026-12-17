import HD44.RInterFacePaid
import HD44.RDensityEstimate
import HD44.RDensitySolve
import HD44.RBlockTrials
import HD44.RDensityLocalLow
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

def allowanceAt (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p))
    (θ x : Vec p) (M L R A g : ℝ) :=
  exp (-R*((I.card:ℝ)*Dsize n p)) +
    ballFactor M A (exp L) g ^ I.card *
      (HD44.budget n 0 W Y + ∑ j ∈ I,columnCost Y j) * exp (-(∑ i,θ i*x i)/2)

def spatialBudget (Y : Rows n p) (W : Weights p C) (I : Finset (Fin p))
    (θ s x : Vec p) (ν : ProbabilityMeasure ℝ) (q t M L R A g σ c₀ H : ℝ) :=
  (allowanceAt Y W I θ x M L R A g + gapDensity Y q t s θ x ν I σ c₀ H) /
    (2*Real.pi)^I.card

theorem canonical_price
    (ctl : FaceControl M κ K L G H (markedFacePrice η T K (uniformPrice η T κ) M κ) A g τ)
    (gp : 0 < g) (rate : goalRate n p < τ)
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ) (pa : padded η t)
    (ok : good P M 1 δ W Y)
    (ba : uniformPrice η T κ*fittedBase M T κ ≤ B) (ap : 1 ≤ B) (we : W.w = invoice F q B)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p) (ss : ∀ i,|s i|=1)
    (sp : 0 < σ) (su : σ^2*((I.card:ℝ)*Dsize n p) ≤ 1)
    (small : goalRate n p < (exp (√(Real.pi / min g 1)) ^ 2)⁻¹)
    (ln : 0 ≤ L) (pay : H^2 + L + 1 + R ≤ G) (c₀ : ℝ)
    (z : I → ℝ) (room : (2/κ)^2 * ∑ j : I, z j^2 ≤ L*((I.card:ℝ)*Dsize n p)) :
    ∃ θ : Vec p, On θ I ∧ Through Y I s θ (extendI I z) ∧
      (∑ j,θ j^2) ≤ L*((I.card:ℝ)*Dsize n p) ∧
      0 ≤ ∑ j,θ j*extendI I z j ∧
      ‖lowDensity Y (labels p) (coefficients n (chart Y q t)) s θ (extendI I z) ν I σ c₀ -
        innerDensity Y q t s θ (extendI I z) ν I σ c₀ H‖ ≤
        spatialBudget Y W I θ s (extendI I z) ν q t M L R A g σ c₀ H := by
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have cl := close_trimmed reg.small ok.1 mn (by norm_num : (1:ℝ) ≤ 4)
  obtain ⟨θ,hon,eq,nrm⟩ := solve_fit mn kp law reg cl io (fun i _ => ss i) z
  have th : Through Y I s θ (extendI I z) := eq
  have up := nrm.trans room
  have inc := fitted_incidence mn ep kp ku law fac loc lo rs pa ok ba ap we I
  have est := ctl n p rate P Y law.std law.spec ok.1 ν hv I ne io θ s hon up ss q t _ W inc
  have sm : σ^2/2 * ∑ i,θ i^2 ≤ L*I.card := by
    have kk : (1:ℝ) ≤ I.card := by exact_mod_cast ne.card_pos
    linarith only [ln,mul_le_mul_of_nonneg_left up (sq_nonneg σ),
      mul_le_mul_of_nonneg_left su ln,mul_le_mul_of_nonneg_left kk ln]
  refine ⟨θ,hon,th,up,nonneg_at hon th,(local_low hv hon sp gp est (extendI I z) c₀).trans ?_⟩
  exact div_le_div_of_nonneg_right (add_le_add
    (density_price ne hon th sm small ln pay W M A) le_rfl) (by positivity)

end HD44.Six.Counts.SparseRank.Tiles
