import HD44.WBridge
import HD44.WMove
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


def unshiftedError (Y : Rows n p) (q t : ℝ) (ν : ProbabilityMeasure ℝ) (I : Finset (Fin p))
    (κ R H : ℝ) :=
  evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t) - fittedApprox ν Y q t t I

/-- This comparison has a single level t. It is independent of the smoothing
index, the auxiliary frequency cutoff and the two calibration displacements. -/
def CentralAt (Y : Rows n p) (W : Weights p C) (F : Mat p) (q t : ℝ) (ν : ProbabilityMeasure ℝ)
    (I : Finset (Fin p)) (κ T R H Z : ℝ) : Prop :=
  |unshiftedError Y q t ν I κ R H| ≤ BlockCost F q I (colSum Y W I) Z +
    exp (-blockExponent n p I.card T κ)/4

def levelPrice (η M K T κ U : ℝ) := (1+U)*movePrice η M K T κ
def totalPrice (η M K T κ S Z V U : ℝ) :=
  (2*(V*shiftSize S M)+Z) + levelPrice η M K T κ U

theorem total_nn (η M K T κ : ℝ) (sn : 0 ≤ S) (zn : 0 ≤ Z) (vn : 0 ≤ V) (un : 0 ≤ U) :
    0 ≤ totalPrice η M K T κ S Z V U := by
  have p := zero_le_one.trans (movePrice_one η M K T κ)
  have w := shiftSize_nn sn M
  unfold totalPrice levelPrice
  positivity

theorem central_to_low
    (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P F) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (pt : padded η t) (pa : padded η α) (ok : good P M 1 δ W Y)
    (ap : 1 ≤ A) (ba : moveBase η M K T κ ≤ A) (we : W.w = invoice F q A)
    (hv : ν = W₁ ∨ ν = W₂) (ne : I.Nonempty) (io : I.card ≤ order n p)
    (sn : 0 ≤ S) (hs : |sign| ≤ 1)
    (side : r' = 2*blurWidth n p I.card q ∨ r' = -(2*blurWidth n p I.card q))
    (rq : |r'| * q ≤ 1) (cp : 0 < c₀) (rate : goalRate n p < (exp (H/c₀+1) ^ 2)⁻¹)
    (bn : 0 ≤ B) (xn : 0 ≤ X) (zn : 0 ≤ Z) (vn : 0 ≤ V) (un : 0 ≤ U)
    (cap : totalPrice η M K T κ S Z V U + comparisonCost η M T κ (B+X) ≤ A^2)
    (tile : OnTile Y W q t ν I κ σ c₀ R H T B)
    (sm : SmallBlur Y q t ν I κ σ c₀ R H X)
    (mv : LocalVariation Y q t ν I F κ R H V)
    (dist : |t-α| ≤ U * √(HD44.budget n 0 W Y))
    (cen : CentralAt Y W F q t ν I κ T R H Z) :
    LowMatch Y (labels p) (coefficients n (chart Y q t)) ν I σ
      (fun i => center Y W q t S M sign i + r') (innerBall n I R) (fittedApprox ν Y q α t I)
      (A^(2*I.card)*(colSum Y W I) * joint (table F q) I + exp (-blockExponent n p I.card T κ)/2)
      (spatialScale κ R) (frequencyBill R T κ) c₀ := by
  refine local_fitted mn ep kp ku law fac loc lo rs pt ok hv ne io sn hs rq cp rate
    bn xn (total_nn η M K T κ sn zn vn un) cap tile sm ?_
  have sh := shift_transfer mn kp law loc rs ok hv ne io sn hs side rq cp rate vn mv
  have cj := fit_move mn ep kp ku law fac loc lo rs ok.1 pa pt ap ba we hv ne io un dist
  have w := colSum_nn Y W I
  have p := zero_le_one.trans (movePrice_one η M K T κ)
  have snn := shiftSize_nn sn M
  have g : 0 ≤ 2*(V*shiftSize S M) := by positivity
  have ln : 0 ≤ levelPrice η M K T κ U := by unfold levelPrice; positivity
  have step : |fittedApprox ν Y q t t I - fittedApprox ν Y q α t I| ≤
      BlockCost F q I (colSum Y W I) (levelPrice η M K T κ U) := by
    rw [fittedApprox,fittedApprox,addJet,addJet,add_sub_add_left_eq_sub]
    unfold BlockCost levelPrice
    rw [mul_pow]
    apply cj.trans
    apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
    apply mul_le_mul_of_nonneg_right _ w
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg p _)
    exact (le_add_of_nonneg_left zero_le_one).trans
      (le_self_pow₀ (le_add_of_nonneg_right un) ne.card_pos.ne')
  have a := block_add (F:=F) (q:=q) ne w g zn le_rfl
  have d := block_add (F:=F) (q:=q) ne w (add_nonneg g zn) ln le_rfl
  let c := evenCoreMass Y q t ν I κ 0 R H (boundAt (trim Y) q t)
  refine (abs_sub_le _ c _).trans ((add_le_add sh ((abs_sub_le c (fittedApprox ν Y q t t I) _).trans
    (add_le_add cen step))).trans ?_)
  unfold totalPrice
  linarith only [a,d]

end HD44.Six.Counts.SparseRank.Tiles
