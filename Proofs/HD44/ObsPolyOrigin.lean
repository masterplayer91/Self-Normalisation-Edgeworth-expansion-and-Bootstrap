import HD44.ObsPolyTree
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

open scoped ContDiff
open Steps Tilt.Jet
variable {x₀ : Slot p → ℝ}
theorem bounded_sheet [NeZero m] (f4 : ∀ t, |coord4 P n x₀ t| ≤ 4*widthGram n p M 4)
    (f6 : ∀ t, |coord33 P n x₀ t| ≤ 2*widthGram n p M 4)
    (eq : scatter P n x₀ = gram D) (h : Central n D q η T a)
    (hi : I.card ≤ order n p) :
    |fourSheet P n q a x₀ I + pairedSheet P n q a x₀ I| ≤
      fixedCost n D q a η T I * widthGram n p M 4 := by
  have u := bound4 h hi (J:=fun _ => 0) (fun _ => le_rfl) (s:=mu n p)
  have w := bound33 h hi (J:=fun _ => 0) (fun _ => le_rfl) (s:=mu n p)
  simp only [Jet.price,sum_const_zero,add_zero,one_mul] at u w
  have u' := cost_contraction (coef4 n D q a I) _ _ f4 u
  have w' := cost_contraction (coef33 n D q a I) _ _ f6 w
  simp only [fourSheet,pairedSheet,truncateAt,hi,if_true,eq,co4,co33,response_gram]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  exact (add_le_add u' (mul_le_mul_of_nonneg_left w' (by norm_num : (0:ℝ)≤1/2))).trans_eq
    (by unfold fixedCost;ring)

theorem correction_of_coordinates [NeZero m] (f4 : ∀ t, |coord4 P n x₀ t| ≤ 4*widthGram n p M 4)
    (f6 : ∀ t, |coord33 P n x₀ t| ≤ 2*widthGram n p M 4)
    (eq : scatter P n x₀ = gram D) (h : Central n D q η T a) :
    |correctionAt P n q a x₀| ≤ totalCost n D q a η T * widthGram n p M 4 := by
  rw [correctionAt,←tally_add]
  unfold totalCost tally partialSum layer
  rw [sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro k hk
  rw [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro I hi
  exact bounded_sheet f4 f6 eq h ((mem_powersetCard.mp hi).2.le.trans
    (Nat.le_of_lt_succ (mem_range.mp hk)))


theorem correction_zero [NeZero m] (mn : 0 ≤ M) (mom : Sixth (P:Measure (Vec p)) M)
    (reg : Regime n p M κ) (eq : scatter P n 0 = gram D) (h : Central n D q η T a) :
    |correctionAt P n q a 0| ≤ totalCost n D q a η T * widthGram n p M 4 := by
  have e (s : Slot p) : |addCenter P n 0 s| ≤ widthGram n p M 4 := by
    rw [addCenter,Pi.zero_apply,add_zero]
    exact shift_width mn mom reg.small s
  have nn := (abs_nonneg _).trans (e (.cov 0 0))
  apply correction_of_coordinates _ _ eq h
  · intro t
    exact (e _).trans (by linarith only [nn])
  · intro t
    rw [coord33,abs_mul]
    exact (mul_le_mul (e _) (e _) (abs_nonneg _) nn).trans
      (by nlinarith only [mul_le_mul_of_nonneg_left reg.cap nn,nn])

theorem origin_chart (mn : 0 ≤ M) (ep : 0 < η) (kp : 0 < κ) (ku : 0 < K)
    (law : Laws P M κ K b ρ) (loc : Location n p q T)
    (pos : located p q η δ K) (tiny : T*widthGram n p M 4 ≤ δ/4)
    (rs : goalRate n p < window η M K T κ)
    (ac : a ∈ Set.Icc η (1-η))
    (cost : CostBound P n M q a η T L) (room : L * widthGram n p M 4 ≤ η/2) :
    ∃ D : Rows p p, scatter P n 0 = gram D ∧ Central n D q η T a ∧
      Central n D q η T (a-correctionAt P n q a 0) := by
  obtain ⟨D,e⟩ := line_factor P (0:Rows n p) (v:=0) ⟨le_rfl,zero_le_one⟩
  rw [zero_smul] at e
  have reg := regime mn kp (lt_min_iff.mp rs).1
  have cl : withinChart P n M (gram D) := by
    rw [←e]
    exact close_zero mn law.mom reg.small
  have a₀ := central_chart mn ep kp ku law loc pos tiny rs cl
    (a:=a) (by constructor <;> linarith [ac.1,ac.2])
  have nn := (abs_nonneg _).trans (shift_width (n:=n) mn law.mom reg.small (.cov 0 0))
  have z := (correction_zero mn law.mom reg e a₀).trans
    ((mul_le_mul_of_nonneg_right (cost D cl) nn).trans room)
  refine ⟨D,e,a₀,central_chart mn ep kp ku law loc pos tiny rs cl (central_shift ac ?_)⟩
  rwa [sub_right_comm,sub_self,zero_sub,abs_neg]

end Observed
end Cubic
end Osc
end HD44.Six
