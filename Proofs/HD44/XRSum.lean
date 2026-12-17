import HD44.XRMeasure
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Correction Osc.Cubic.Observed
open Uniform.Cubic (pair)
open Uniform.Cubic.Weighted (Graded)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {n p : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {H M C B K : ℝ} {a : Fin p → ℂ} {b : Slot p → ℂ} {d : ℕ}


def offset (P : RowLaw p) (n : ℕ) : Slot p → ℝ
  | .cov j k => -(mu n p^2)*(n*correl P j k)
  | _ => 0

theorem increment_eq (P : RowLaw p) (X : Rows n p) (s : Slot p) :
    Slot.increment P X s = offset P n s + ∑ i, rawSlot n s (X i) := by
  cases s with
  | cov j k =>
    simp only [Slot.increment,v2,gram,offset,rawSlot,comp,trim]
    rw [mul_sub,mul_sum,neg_mul,sub_eq_add_neg,add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring
  | third j k l => simp only [offset,zero_add]; rfl
  | fourth j k l m => simp only [offset,zero_add]; rfl

theorem delta_center (P : RowLaw p) (n : ℕ) [NeZero n] (s : Slot p) :
    delta P n s = offset P n s + n * ∫ x, rawSlot n s x ∂(P:Measure (Vec p)) := by
  let f := rawSlot n s
  have fi := rawSlot_int P n s
  have pr := sample_row_preserving P (n:=n)
  have ui (i : Fin n) (_ : i ∈ univ) : Integrable (fun x => f (x i)) (sample P n) :=
    ((pr i).integrable_comp fi.aestronglyMeasurable).mpr fi
  have eq' (i : Fin n) : (∫ x, f (x i) ∂sample P n) = ∫ y, f y ∂(P:Measure (Vec p)) := by
    have t := integral_map (μ:=sample P n) (f:=f) (pr i).measurable.aemeasurable
      (by rw [(pr i).map_eq];exact fi.aestronglyMeasurable)
    rw [(pr i).map_eq] at t
    exact t.symm
  unfold delta
  simp_rw [increment_eq]
  rw [integral_add (integrable_const _) (integrable_finset_sum _ ui),integral_finset_sum _ ui]
  simp_rw [eq']
  simp [f]

theorem sum_slot (P : RowLaw p) (X : Rows n p) (s : Slot p) :
    (∑ i, centeredSlot P n s (X i)) = centered P X s := by
  simp only [Osc.Cubic.Observed.centered,centeredSlot,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,delta_center,increment_eq,add_sub_add_left_eq_sub]

theorem marks_eq (P : RowLaw p) (n : ℕ) (b : Slot p → ℂ) (x : Vec p) :
    mark P n b 2 x + mark P n b 3 x + mark P n b 4 x =
      ∑ s, b s * (centeredSlot P n s x : ℂ) := by
  rw [mark,mark,mark,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro s _
  cases s <;> simp [degree]

theorem sum_marks (P : RowLaw p) (b : Slot p → ℂ) (X : Rows n p) :
    (∑ i, (mark P n b 2 (X i) + mark P n b 3 (X i) + mark P n b 4 (X i))) =
    ∑ s, b s * (centered P X s : ℂ) := by
  simp_rw [marks_eq]
  rw [sum_comm]
  simp_rw [←mul_sum,←Complex.ofReal_sum,sum_slot]

theorem sum_num (P : RowLaw p) (a : Fin p → ℂ) (X : Rows n p) :
    (∑ i, num P n a (X i)) = (∑ i, raw n a (X i)) -
      (n:ℂ) * ∫ x, raw n a x ∂(P : Measure (Vec p)) := by
  simp only [num,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

end HD44.Six.Counts.SparseRank.Pop
