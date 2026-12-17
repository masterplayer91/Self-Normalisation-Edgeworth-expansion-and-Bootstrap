import HD44.ObsPolyRelative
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


def faceFactor (η T K A : ℝ) :=
  4 * (Jet.factor η T K A 4 / 24) + Jet.factor η T K A 6 / 144

def relativePrice (η M K T κ B : ℝ) :=
  let A := observedBase B M T κ
  faceFactor η T K A * (Counts.price K T A + 1)

def RelativeCosts (P : RowLaw p) (n : ℕ) [NeZero n] (M q a B : ℝ) :=
  ∀ D : Rows p p, withinChart P n M (gram D) →
    Relative n D q a (mu n p) (lane4 p) B ∧ Relative n D q a (mu n p) (lane6 p) B

theorem relative_total [NeZero m] (mn : 0 ≤ M) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (fac : Factor P G₀) (loc : Location n p q T)
    (reg : Regime n p M κ) (cl : withinChart P n M (gram D)) (h : Central n D q η T a)
    (bp : 1 ≤ B)
    (f4 : Relative n D q a (mu n p) (lane4 p) B)
    (f6 : Relative n D q a (mu n p) (lane6 p) B) :
    totalCost n D q a η T ≤ relativePrice η M K T κ B := by
  let A := observedBase B M T κ
  have an : 0 ≤ A := observedBase_nn kp bp
  let J := fun _ : Fin p => (0:ℝ)
  have nn : ∀ i,0 ≤ J i := fun _ => le_rfl
  have small : ∑ i,incidenceCost G₀ q A i * J i ≤ 1 := by simp [J]
  have x := relative_to_faces mn kp law fac loc reg cl h (single_lane4 p) (by decide) bp f4
  have y := relative_to_faces mn kp law fac loc reg cl h (single_lane6 p) le_rfl bp f6
  have cp : 0 ≤ Counts.price K T A + 1 := add_nonneg (Real.exp_nonneg _) zero_le_one
  have ip := (Winner.inv_pos h.gate.ep h.gate.tp).le
  have fn : 0 ≤ faceFactor η T K A :=
    add_nonneg (mul_nonneg (by norm_num) (div_nonneg (Jet.Frame.loss_nn ip cp _) (by norm_num)))
      (div_nonneg (Jet.Frame.loss_nn ip cp _) (by norm_num))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (face_sum ku law fac loc an nn small) fn)
  unfold totalCost
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_sum]
  apply sum_le_sum
  intro I hi
  have bound := (mem_powersetCard.mp hi).2.le.trans (Nat.le_of_lt_succ (mem_range.mp hk))
  have u := (uniform_bound h ku law fac loc an nn small x bound).2
  have v := (uniform_bound h ku law fac loc an nn small y bound).2
  exact (add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right u
    (by norm_num : (0:ℝ) ≤ 24)) (by norm_num : (0:ℝ) ≤ 4))
    (div_le_div_of_nonneg_right v (by norm_num : (0:ℝ) ≤ 144))).trans_eq
      (by unfold faceFactor;ring)

theorem cost_of_relative (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η)) (bp : 1 ≤ B)
    (rel : RelativeCosts P n M q a B) :
    CostBound P n M q a η T (relativePrice η M K T κ B) := by
  obtain ⟨F,fac⟩ := factor_exists kp.le law.spec
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have pa : padded η a := by constructor <;> linarith [ac.1,ac.2]
  intro D cl
  have h := central_chart mn ep kp ku law loc pos tiny rs cl pa
  obtain ⟨u,v⟩ := rel D cl
  exact relative_total mn kp ku law fac loc reg cl h bp u v

end Observed
end Cubic
end Osc
end HD44.Six
