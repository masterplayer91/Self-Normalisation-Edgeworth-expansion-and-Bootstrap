import HD44.RLevelNormalize
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.TrialPoly
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
open Tilt.Jet
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p k : ℕ} [NeZero n] [NeZero p] {Y D : Rows n p}
variable {q c T U V r : ℝ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop}

namespace SBump

/-- Positive-order derivatives are charged at most one inverse square.
The empty word instead has an absolute unit bound. -/
structure Priced (P : E → Prop) (z : E) (q U : ℝ) (f : E → ℝ) : Prop where
  nn : 0 ≤ U
  smooth : ContDiffAt ℝ ∞ f z
  unit : |f z| ≤ 1
  coeff : ∀ ws : List E, ws ≠ [] → (∀ a ∈ ws, P a) → ws.length ≤ 10 →
      |jet ws f z| ≤ U/q^2

theorem cap_mul (cp : 0 < c) (cq : c ≤ q) (un : 0 ≤ U) (k : ℕ) (hk : k ≤ 10) :
    4^k * (U/q^2 * (U/q^2)) ≤ 4^10 * (U/c)^2 / q^2 := by
  have qp := cp.trans_le cq
  have a : U/q^2 ≤ U/c/q := by
    rw [sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left un cp cq) qp.le
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
    (mul_self_le_mul_self (by positivity) a) (by positivity) (by norm_num)).trans_eq ?_
  ring


def cross (c U V : ℝ) := 4^10 * ((U+V)/c)^2
def mix (c U V : ℝ) := U + V + cross c U V

lemma cross_nn (c U V : ℝ) : 0 ≤ cross c U V := by
  unfold cross
  positivity

lemma cross_price (cp : 0 < c) (cq : c ≤ q) (u : 0 ≤ U) (v : 0 ≤ V)
    (k : ℕ) (hk : k ≤ 10) :
    4^k * (U/q^2 * (V/q^2)) ≤ cross c U V / q^2 := by
  have qp := cp.trans_le cq
  apply le_trans _ (cap_mul cp cq (add_nonneg u v) k (by omega))
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [add_div]
  exact mul_le_mul (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left
    (by positivity)) (by positivity) (by positivity)

lemma Priced.mul (hf : Priced P z q U f) (hg : Priced P z q V g)
    (cp : 0 < c) (cq : c ≤ q) : Priced P z q (mix c U V) (f*g) := by
  have qp := cp.trans_le cq
  have un := hf.nn
  have vn := hg.nn
  refine ⟨add_nonneg (add_nonneg un vn) (cross_nn _ _ _), hf.smooth.mul hg.smooth, ?_, ?_⟩
  · rw [Pi.mul_apply,abs_mul]
    exact (mul_le_mul hf.unit hg.unit (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  intro ws ne good len
  have b := (Level.prod_residual hf.smooth hg.smooth (by positivity : 0 ≤ U/q^2)
    (by positivity : 0 ≤ V/q^2) ne good
    (fun xs h l d => hf.coeff xs h d (l.le.trans len))
    (fun xs h l d => hg.coeff xs h d (l.le.trans len))).trans
    (cross_price cp cq un vn _ len)
  have x : |jet ws f z * g z| ≤ U/q^2 := by
    rw [abs_mul]
    exact (mul_le_mul (hf.coeff ws ne good len) hg.unit (abs_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  have y : |f z * jet ws g z| ≤ V/q^2 := by
    rw [abs_mul]
    exact (mul_le_mul hf.unit (hg.coeff ws ne good len) (abs_nonneg _)
      zero_le_one).trans_eq (one_mul _)
  rw [mix,add_div,add_div]
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp x).1,(abs_le.mp y).1,(abs_le.mp b).1],
    by linarith only [(abs_le.mp x).2,(abs_le.mp y).2,(abs_le.mp b).2]⟩

end SBump

end HD44.Six.Counts.SparseRank.TrialPoly
