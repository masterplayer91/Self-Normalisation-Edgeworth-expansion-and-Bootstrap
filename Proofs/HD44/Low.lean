import HD44.Scatter
import HD44.Coverage
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}

namespace Mill
variable [NeZero n] [NeZero p]

open Wild45 (Weight)
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {j k' : Fin p}

/-- Only a deterministic standard-Gaussian question. -/
def lowerChart (P : RowLaw p) (n : ℕ) (M B s η : ℝ) :=
  ∀ y : Rows n p, safe y → closeGram P M B y → cubeRank y s ≤ η/8

theorem restore_low {y z : Rows n p} (stable : safe y ∧ safe z)
    (eq : sameOutside (changed x) y z) (low : cubeRank z s ≤ η/8)
    (gauss : p * gaussTail s ≤ A) (an : 0 ≤ A) (en : 0 ≤ η)
    (small : A*removed x ≤ η/8) : ¬ lowFail y z s (η/4) := by
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have cost : (changed x).card * gaussTail s ≤ η/8 := by
    have est := mul_le_mul (changed_count x)
      ((le_div_iff₀ pp).mpr ((mul_comm _ _).le.trans gauss))
      (show 0 ≤ gaussTail s from measureReal_nonneg)
      (sum_nonneg (fun _ _ => num_nn _ _))
    refine est.trans (le_trans ?_ small)
    unfold removed colAvg;exact le_of_eq (by ring)
  have e := cube_change stable.1 stable.2 eq (le_refl s)
  exact fun q => q ⟨stable.1,by linarith,stable.2,by linarith⟩

theorem low_observed (mom : Sixth (P:Measure (Vec p)) M) (std : standardRows P)
    (mn : 0 ≤ M) (en : 0 < η) (an : 0 < A) (bo : 1 ≤ B) (rs : goalRate n p < 1)
    (sm : (4+2*M)*mu n p < 1) (gauss : p * gaussTail s ≤ A)
    (chart : lowerChart P n M B s η) :
    (sample P n).real {x | lowFail x (trim x) s (η/4)} ≤
    (4 + priceConst 1 0 0 M / (η/(8*A)))*goalRate n p := by
  have b := budget_exception (K:=0) le_rfl mn rs.le mom (uniformWeights p)
    (by positivity : 0 < η/(8*A))
  have q := regular_exception mn mom rs
  rw [add_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans (add_le_add q b))
  intro y hy
  by_contra hn
  simp only [Set.mem_union,Set.mem_setOf_eq,not_or,not_not,not_le] at hn
  have reg := hn.1
  have stable := safe_both (core_support std reg sm rs)
  have small : A*removed y ≤ η/8 := by
    have m := (removed_le (ω:=uniformWeights p) (fun _ => le_rfl) y).trans hn.2.le
    linarith only [(le_div_iff₀ (by positivity : 0 < 8*A)).mp m]
  exact restore_low stable (trim_same y)
    (chart _ stable.2 (close_trimmed rs reg mn bo)) gauss an.le en.le small hy

theorem low_fitted (wt : Weight ν) (bp : 0 < B) (bn : ∀ᵐ w ∂(ν:Measure ℝ), |w| ≤ B)
    (ac : (ν:Measure ℝ) ≪ volume) (std : standardRows P) (rs : goalRate n p < 1)
    (sm : (4+2*M)*mu n p < 1) (gauss : p * gaussTail s ≤ A)
    (chart : lowerChart P n M B s η) (g : design P M x) (en : 0 ≤ η) (an : 0 ≤ A)
    (small : A*removed x ≤ η/8) :
    (sample ν n).real {w | lowFail (weighted x w) (weighted (trim x) w) s (η/4)} ≤
       4*goalRate n p := by
  refine (real_ae ?_).trans (calm_exception wt bp bn g)
  filter_upwards [weighted_ae ac (core_support std g sm rs), support_sample (n:=n) bn]
    with w stable hw
  intro bad calmw
  have cap (i) : |w i| ≤ B := by rw [←hw i];exact cap_core bp.le _
  exact restore_low stable (weighted_same x w)
    (chart _ stable.2 (close_weighted rs g cap calmw)) gauss an en small bad

end Mill
end HD44.Six
