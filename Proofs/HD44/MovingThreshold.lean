import HD44.CutStability
import HD44.LocalProbeGoal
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

set_option linter.unusedSectionVars false

def exceed (Y : Rows n p) (q a : ℝ) (j : Fin p) :=
  (crosses n Y q a).Nonempty ∧ 0 < columnNorm Y j ∧
  cut n Y q a * columnNorm Y j < |∑ i,Y i j|

theorem flagged_iff (qp : 0 < q) (Y : Rows n p) (a : ℝ) (j : Fin p) :
    j ∈ flags Y q a ↔ exceed Y q a j := by
  rw [flags_as_cut Y qp,overCut,mem_filter]
  simp only [mem_univ,true_and,exceed]
  by_cases h : (crosses n Y q a).Nonempty
  · have cq : q ≤ cut n Y q a := le_csInf h (fun _ hh => crosses_lower _ _ _ _ hh)
    by_cases p : 0 < columnNorm Y j
    · simp only [component,abs_div,abs_of_pos p,lt_div_iff₀ p,p,true_and]
    have eq := le_antisymm (le_of_not_gt p) (show 0 ≤ columnNorm Y j from sqrt_nonneg _)
    simp [component,eq,not_lt.mpr (qp.trans_le cq).le]
  simp [h]

variable {Ω : Type*} [MeasurableSpace Ω]

theorem intersection_eq (qp : 0 < q) (D : Ω → Rows n p) (t : Ω → ℝ)
    (I : Finset (Fin p)) :
    {x | I ⊆ flags (D x) q (t x)} =
      {x | ∀ j ∈ I, exceed (D x) q (t x) j} := by
  ext x
  simp only [Set.mem_setOf_eq,Finset.subset_iff,flagged_iff qp]

/-- A direct formulation of the analytic estimate using random thresholds
and unnormalized sums. This holds for arbitrary levels t, including those
computed from the same data. -/
theorem estimate_iff (qp : 0 < q) (μ : Measure Ω) (D : Ω → Rows n p) (t : Ω → ℝ)
    (F : Mat p) (A T κ V : ℝ) (e : Fin p → ℝ) (f : Sheet p) :
    Estimate μ (fun x => flags (D x) q (t x)) n F q A T κ V e f ↔
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      (∀ j ∈ I, A^I.card * losses V e j ≤ 1) →
      |μ.real {x | ∀ j ∈ I, exceed (D x) q (t x) j} - f I| ≤ localError n F q A T κ V e I := by
  simp only [Estimate,intersection_eq qp D t]

theorem fixed_level_lipschitz (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (lo : lowerChart P n M 4 q η) (rs : goalRate n p < window η M K T κ)
    (design : Mill.design P M Y) (pa : padded η a) (pu : padded η u) :
    q * |cut n (trim Y) q u - cut n (trim Y) q a| ≤ Winner.inverseCost η T * |u-a| := by
  have cl := close_trimmed (regime mn kp (lt_min_iff.mp rs).1).small design mn
    (by norm_num : (1:ℝ) ≤ 4)
  exact (uniform_control mn ep kp ku law loc lo rs cl).lipschitz pa pu

end SparseRank
end Counts
end HD44.Six
