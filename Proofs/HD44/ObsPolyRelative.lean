import HD44.ObsPolyFinal
import HD44.GJetRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Osc
open Mill Window
open Wild45 (phi)
variable [NeZero n] [NeZero p] {q : ℝ}

open Correction
variable {F : Faces n p} {j : Fin p} {α : Index p → ℝ}
open GaussianPair

open Accept
open scoped Classical
variable {G : Fin n → Set (Vec p)} {x : Rows n p}

open Wild45 (setAt)
variable {S : Finset (Fin n)} {i : Fin n} {z : Vec p × Vec p}

namespace Cubic
variable (d : Cubic p)

variable {e : Index p} (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)

set_option linter.unusedSectionVars false
namespace Observed

open Counts.SparseRank
open Counts.SparseRank.TrialPoly (entryD line_cubic line_deriv)
open Counts.SparseRank.Tilt
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
variable {ω : Weights p C} {Y : Rows n p} {I : Finset (Fin p)}
variable {D : Rows m p} {E : Rows k p}

open Counts
open Tilt.Jet
variable {G₀ : Counts.Mat p} {U : Fin k → Fin p → Params p}


theorem diagonal_of_chart (mn : 0 ≤ M) (kp : 0 < κ)
    (law : Laws P M κ K b ρ) (fac : Factor P G₀) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T a)
    (I : Finset (Fin p)) (size : I.card ≤ order n p) :
    |diagonal n D q a I| ≤ cover (table G₀ q) (fittedBase M T κ) I := by
  rw [diagonal]
  rcases eq_empty_or_nonempty I with rfl|ne
  · rw [cover,joint_eq]
    letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
    simp [hits]
  have u := hit_cost_of_chart mn kp law fac loc cl reg h.interior.le ne size
  have hn : 0 ≤ hits D (cut n D q a) I := measureReal_nonneg
  rw [abs_of_nonneg hn]
  refine (le_mul_of_one_le_left hn (one_le_pow₀ (Real.one_le_exp (by norm_num)))).trans (u.trans ?_)
  rw [cover,cover,fittedBase,mul_pow,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (joint_nn (table_nn _ _) _)
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg base_nn _)
  have bp := block_price_nn (m:=0) (T:=T) kp
  exact (le_add_of_nonneg_left zero_le_one).trans
    (le_self_pow₀ (by linarith : 1 ≤ 1+blockPrice 0 T κ) ne.card_pos.ne')

def observedBase (B M T κ : ℝ) := 6 * (wordFactor * (B * fittedBase M T κ))

theorem observedBase_nn (kp : 0 < κ) (bp : 1 ≤ B) : 0 ≤ observedBase B M T κ := by
  have h := block_price_nn (m:=0) (T:=T) kp
  have f := base_nn (M:=M) (T:=T) (κ:=κ)
  have bn := zero_le_one.trans bp
  unfold observedBase wordFactor fittedBase
  positivity

theorem relative_to_faces [NeZero m] (mn : 0 ≤ M) (kp : 0 < κ)
    (law : Laws P M κ K b ρ) (fac : Factor P G₀) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T a)
    (sl : SingleLane U) (hk : k ≤ 6) (bp : 1 ≤ B)
    (rel : Relative n D q a (mu n p) U B) :
    Jet.Faces n D q a (mu n p) (fun _ => 0) (fun _ => le_rfl) U G₀ (observedBase B M T κ) := by
  have r := relative_words h bp (diagonal_of_chart mn kp law fac loc reg cl h) rel
  have b := block_price_nn (m:=0) (T:=T) kp
  have f := base_nn (M:=M) (T:=T) (κ:=κ)
  have bn := zero_le_one.trans bp
  have an : 0 ≤ B * fittedBase M T κ := by unfold fittedBase;positivity
  exact plain_faces sl hk (by unfold wordFactor;positivity) (words_plain an sl hk r) _

end Observed
end Cubic
end Osc
end HD44.Six
