import HD44.FittedDiagonal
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

open Correction (height height_nn Majorant PathData unitSeg bound4 cubic)
open Winner (inverseCost)
variable {ω : Weights p C} {j : Fin p}

/-- Endpoint estimate needed in the older Taylor-face route. It holds
for any root of the finite sparse equation above the lower chart. -/
theorem face_endpoint (ctrl : Control (trim Y) q η T (fee M K T κ * goalRate n p))
    (ht : height Y j ≤ 2) (pa : padded η a) (eq : IsRoot (trim Y) q a s) :
    q * |Correction.cutoff Y j a - height Y j * s| ≤
      (2 * inverseCost η T * fee M K T κ) * goalRate n p := by
  have h := ctrl.any_error pa eq
  unfold Correction.cutoff
  rw [←mul_sub,abs_mul,abs_of_nonneg (height_nn Y j),mul_left_comm]
  exact (mul_le_mul ht h (mul_nonneg ctrl.gate.qp.le (abs_nonneg _))
    (by norm_num)).trans_eq (by ring)

/-- The smooth segment and fourth-derivative estimate remain inputs.
There is no hypothesis involving the exact inverse at its endpoint. -/
def path_of_root (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q (locationCost η K))
    (lo : lowerChart P n M 4 q η)
    (rs : goalRate n p < window η M K (locationCost η K) κ)
    (small : goalRate n p < Mill.limit η M K) (design : Mill.design P M Y)
    (pa : padded η a) (eq : IsRoot (trim Y) q a s)
    (room : 2 * inverseCost η (locationCost η K) * fee M K (locationCost η K) κ ≤ H)
    {U : Majorant ω j H} (f : ℝ → ℝ) (endpoint : f 1 = height Y j * s)
    (jet : cubic f = v) (cd : ContDiffOn ℝ 4 f unitSeg)
    (fourth : ∀ t ∈ unitSeg, q * |iteratedDerivWithin 4 f unitSeg t| ≤ bound4 P Y U) :
    PathData P Y q a v U where
  f := f
  endpoint := by
    have smallY := (Correction.chart_of_sample mn ep law.std small loc lo design).small j
    have cl := close_trimmed (regime mn kp (lt_min_iff.mp rs).1).small design mn
      (by norm_num : (1:ℝ) ≤ 4)
    have ctrl := uniform_control mn ep kp ku law loc lo rs cl
    rw [endpoint]
    exact (face_endpoint ctrl smallY pa eq).trans (mul_le_mul_of_nonneg_right room goal_pos.le)
  jet := jet
  cd := cd
  fourth := fourth

/-- Uniform constants, independent of dimension and sample size. -/
theorem uniform_rank_and_inverse (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (T b ρ : ℝ) :
    ∃ C τ : ℝ, 0 < C ∧ 0 < τ ∧
    ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
    ∀ (P : RowLaw p), Laws P M κ K b ρ →
    ∀ q, Location n p q T → lowerChart P n M 4 q η →
    ∀ Y : Rows n p, closeGram P M 4 Y →
      (∀ s, q ≤ s → |cubeRank Y s - sparse Y s| ≤ C*goalRate n p) ∧
      ∀ a, padded η a → IsRoot Y q a (root Y q a) ∧
        q*|Winner.inverse Y a - root Y q a| ≤ C*goalRate n p := by
  let d := fee M K T κ
  let C := max 1 (max d (inverseCost η T*d))
  refine ⟨C,window η M K T κ,zero_lt_one.trans_le (le_max_left _ _),window_pos mn ep kp _ _,?_⟩
  intro n p nn pp small P law q loc lo Y cl
  have ctrl := uniform_control mn ep kp ku law loc lo small cl
  have d₁ : d ≤ C := le_max_of_le_right (le_max_left _ _)
  have d₂ : inverseCost η T*d ≤ C := le_max_of_le_right (le_max_right _ _)
  refine ⟨fun s hs => (ctrl.bound s hs).trans (mul_le_mul_of_nonneg_right d₁ goal_pos.le),?_⟩
  intro a pa
  refine ⟨ctrl.root_spec pa,(ctrl.root_error pa).trans ?_⟩
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right d₂ goal_pos.le

end SparseRank
end Counts
end HD44.Six
