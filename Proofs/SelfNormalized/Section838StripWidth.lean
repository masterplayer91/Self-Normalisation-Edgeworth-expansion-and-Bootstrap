import SelfNormalized.Section838StripScore
open Real MeasureTheory ProbabilityTheory Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
open Base
open OrdinaryWildThreeHalves.EvenFit.Motion (Score)
open OrdinaryWildThreeHalves.EvenFit.Moving (shift Guard weight mesh)
variable {ι : Type*} [Fintype ι] {k m n p : ℕ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {M κ U L A B D K ρ u γ τ s g C H L₀ c d a b r R γ₀ η δ : ℝ}
variable {ω : Fin p → ℝ} {Y : (Fin p → ℝ) → ℝ}
set_option maxHeartbeats 3000000
variable (w : Weights ι p)

/-- Pay the extra calibration width on each half separately. Doubling H
is necessary because the exponential part is convex. -/
def half (n : ℕ) (D M τ B L d : ℝ) (Y : (Fin p → ℝ) → ℝ)
    (H c : ℝ) (ω : Fin p → ℝ) (x : Rows m p) :=
  w.radius n D M τ B L d Y x + c*bill (logSize n p ^ 3/n) (2*H)
    (logSize n p ^ 3/(n:ℝ)^2) ω x

theorem half_meas (ym : Measurable Y) :
    Measurable (half (m:=m) w n D M τ B L d Y H c ω) := by
  unfold half Weights.radius pad Forms.meanWidth Forms.meanCost vectorMean empirical
    expandedU Forms.envelope Weights.lin scalar applySum Weights.forms bill column paid
  fun_prop

theorem bill_positive [NeZero n] [NeZero p] (hn : 0 ≤ H) (nn : ∀ j,0 ≤ ω j)
    (x : Rows m p) :
    0 ≤ bill (logSize n p ^3/n) (2*H) (logSize n p ^3/(n:ℝ)^2) ω x := by
  have dn := zero_lt_one.trans_le (logSize_ge_one n p)
  exact add_nonneg (by positivity) (sum_nonneg fun j _ =>
    mul_nonneg (nn j) (col_nn (by positivity) (by positivity) _ _))

theorem half_guard [NeZero n] [NeZero m] [NeZero p]
    (le : m ≤ n) (mn : 0 ≤ M) (bn : 0 ≤ B) (ln : 0 ≤ L)
    (gn : 0 ≤ g) (gb : g ≤ B*√D) (sl : 1+|s| ≤ L*√D)
    (dd : logSize n p ≤ D) (lw : weight A ρ u ≤ L)
    (hn : 0 ≤ H) (cn : 0 ≤ c) (nn : ∀ j,0 ≤ ω j)
    (Y : (Fin p → ℝ) → ℝ) (τ d : ℝ) :
    let W := half (m:=m) w n D M τ B L d Y H c ω
    (∀ x,0 ≤ W x) ∧ Guard n A ρ u s (scaled n g Y) W := by
  intro W
  have dn := (logSize_ge_one n p).trans dd
  have dp := zero_lt_one.trans_le (logSize_ge_one n p)
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have z : (m:ℝ)/n ≤ 1 := (div_le_one np).mpr (Nat.cast_le.mpr le)
  have cap (x : Rows m p) :=
    pad_control n mn bn ln dn (show 0 ≤ (0:ℝ) by simp) (zero_le_one.trans dn)
      gn gb sl (block_nonneg (F:=w.forms) (f:=w.lin) (m:=vectorMean) x τ d)
      (by positivity) z τ (empirical Y x)
  have more (x : Rows m p) : w.radius n D M τ B L d Y x ≤ W x :=
    le_add_of_nonneg_right (mul_nonneg cn (bill_positive hn nn x))
  refine ⟨fun x => (cap x).2.2.2.trans (more x),?_⟩
  intro x
  rw [shift_exact]
  refine ⟨(cap x).2.1.trans (more x),?_⟩
  refine le_trans ?_ ((cap x).2.2.1.trans (more x))
  unfold mesh
  rw [mul_div_assoc]
  exact mul_le_mul lw (div_le_div_of_nonneg_right (pow_le_pow_left₀ dp.le dd 2) np.le)
    (by positivity) ln

#print axioms half_guard
end OrdinaryWildThreeHalves.Calibration.Endpoints.Strip
