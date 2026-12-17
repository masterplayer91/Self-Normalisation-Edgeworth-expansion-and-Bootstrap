import HD44.RLevelLinear
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly
open WildCountSupport.ProjectionSummation
open Mill GaussianPair Steps Correction
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {m n p k : ℕ} {D : Rows m p} {j : Fin p}
variable {c q s u C N : ℝ} {L : Fin k → Fin p → Params p}

namespace Level
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {f g : E → ℝ} {z : E} {vs : List E} {P : E → Prop} {U V : ℝ}

/-- A universal fixed-order envelope. The extra inverse c controls products
of two normalized derivatives when q is small. -/
def factor (c C : ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => factor c C n + 4^6 * ((2*C)^2 + (factor c C n / c)^2)

theorem factor_nn (c C : ℝ) (n : ℕ) : 0 ≤ factor c C n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [factor];positivity

theorem rad_one (l r : E →L[ℝ] ℝ) (lz : l z = 0) (rz : r z = 0) :
    rad l r z = 1 := by simp [rad,lz,rz]

theorem cap_mul (cp : 0 < c) (cq : c ≤ q) (un : 0 ≤ U) (k : ℕ) (hk : k ≤ 6) :
    4^k * (U/q^2 * (U/q^2)) ≤ 4^6 * (U/c)^2 / q^2 := by
  have qp := cp.trans_le cq
  have a : U/q^2 ≤ U/c/q := by
    rw [sq,div_mul_eq_div_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left un cp cq) qp.le
  refine (mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) hk)
    (mul_self_le_mul_self (by positivity) a) (by positivity) (by norm_num)).trans_eq ?_
  ring

theorem rad_bound (cp : 0 < c) (cq : c ≤ q) (cn : 1 ≤ C)
    (l r : E →L[ℝ] ℝ) (lz : l z = 0) (rz : r z = 0)
    (bd : ∀ a,P a → |l a| ≤ 2*C/q ∧ |r a| ≤ 2*C/q)
    (ne : vs ≠ []) (good : ∀ a ∈ vs,P a)
    (len : vs.length ≤ n) (hi : n ≤ 6) :
    |jet vs (rad l r) z| ≤ factor c C n / q^2 := by
  have qp := cp.trans_le cq
  have cn' := zero_lt_one.trans_le cn
  have sm := (radius l r z).1
  induction n generalizing vs with
  | zero => exact False.elim (by have := List.length_pos_of_ne_nil ne;omega)
  | succ n ih =>
    have fn := factor_nn c C n
    have h : ∀ ws : List E, ws ≠ [] → ws.length < vs.length → (∀ a ∈ ws,P a) →
        |jet ws (rad l r) z| ≤ factor c C n / q^2 :=
      fun ws e k b => ih e b (by omega) (by omega)
    have a := (prod_residual sm sm (by positivity : 0 ≤ factor c C n / q^2)
      (by positivity : 0 ≤ factor c C n / q^2) ne good h h).trans
      (cap_mul cp cq fn _ (len.trans hi))
    rw [rad_one l r lz rz,mul_one,one_mul] at a
    have b := radius_sq l r lz rz (by positivity : 0 ≤ 2*C/q) ne good bd (len.trans hi)
    rw [show 2*C/q * (2*C/q) = (2*C)^2/q^2 by ring] at b
    rw [mul_assoc (2:ℝ),←mul_div_assoc] at b
    rw [factor,add_div]
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [mul_add,add_div]
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp a).2,(abs_le.mp b).1,show 0 ≤ 4^6*(factor c C n/c)^2/q^2 by positivity]
    · linarith only [(abs_le.mp a).1,(abs_le.mp b).2,show 0 ≤ 4^6*(factor c C n/c)^2/q^2 by positivity]

end Level

end HD44.Six.Counts.SparseRank.Tilt.Jet
