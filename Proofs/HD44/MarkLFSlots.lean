import HD44.MarkLFProduct
import HD44.FittedOrthants
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six.MarkLF
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
open scoped Classical
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B : ℝ} {P : RowLaw p}
variable {E Ω ι ι' : Type} [MeasurableSpace E] [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

open Mill Uniform.Cubic
open Wild45 (W₁ W₂ Weight phase phi)
variable {ν : ProbabilityMeasure ℝ}

variable [Fintype ι] [Fintype ι']
variable {Z : Fin n → ℂ} {F : ι → Fin n → ℝ} {T : ι' → Fin n → ℝ}

open Correction
open Counts.SparseRank (noiseSlot order)
variable [NeZero n] [NeZero p] {Y : Rows n p} {I : Finset (Fin p)} {d θ : Vec p}
variable {m D y U G H : ℝ}
set_option linter.unusedSectionVars false

def headArr (Y : Rows n p) (j : ι → Fin p × Fin p) (r : ι) (i : Fin n) :=
  mu n p^2 * (tiny Y i (j r).1 * tiny Y i (j r).2)
def tailArr (Y : Rows n p) (j : ι → Fin p × Fin p) (r : ι) (i : Fin n) :=
  mu n p^2 * (trim Y i (j r).1 * trim Y i (j r).2 - tiny Y i (j r).1 * tiny Y i (j r).2)

theorem exact_split (Y : Rows n p) (j : ι → Fin p × Fin p) (r : ι)
    (w : Vec n) (hw : ∀ i,core 4 (w i) = w i) :
    factor (headArr Y j) r w + factor (tailArr Y j) r w =
      (noiseSlot Y w (j r).1 (j r).2 : ℂ) := by
  unfold factor noiseSlot gram
  rw [←sum_add_distrib,←sum_sub_distrib,mul_sum,Complex.ofReal_sum]
  apply sum_congr rfl
  intro i _
  unfold quad headArr tailArr weighted
  rw [hw]
  push_cast
  ring

theorem head_cap (Y : Rows n p) (j : ι → Fin p × Fin p) (r : ι) (i : Fin n) :
    |headArr Y j r i| ≤ mu n p := by
  rw [headArr,abs_mul,abs_of_nonneg (sq_nonneg _),sq,mul_assoc]
  exact (mul_le_mul_of_nonneg_left (prod_scale mu_pos core_id _ _) mu_pos.le).trans_eq (mul_one _)

theorem head_sum (reg : Regular P M Y) (j : ι → Fin p × Fin p) (r : ι) :
    ∑ i,headArr Y j r i ^2 ≤ mu n p^2 * coreBound n p M := by
  have e := sum_le_sum (s:=univ) fun (i : Fin n) _ =>
    show headArr Y j r i ^2 ≤ mu n p^2 *
      (mu n p ^2 * ((tiny Y i (j r).1)^4 + (tiny Y i (j r).2)^4)/2) from by
      rw [headArr,mul_pow]
      linarith only [mul_nonneg (pow_nonneg (mu_pos (n:=n) (p:=p)).le 4)
        (sq_nonneg ((tiny Y i (j r).1)^2-(tiny Y i (j r).2)^2))]
  rw [←mul_sum,←sum_div,←mul_sum,sum_add_distrib,mul_add] at e
  refine e.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  unfold tiny
  linarith only [reg.reg.2.1 (j r).1,reg.reg.2.1 (j r).2]

theorem tail_sum (reg : Regular P M Y) (j : ι → Fin p × Fin p) (r : ι) :
    ∑ i,|tailArr Y j r i| ≤ bigSquares Y (j r).1 + bigSquares Y (j r).2 := by
  rw [←extra_id,←extra_id,←mul_add,←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro i _
  rw [tailArr,abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_left (one_extra (core_le_cut reg.rs) _ _) (sq_nonneg _)

theorem head_energy (reg : Regular P M Y) (j : ι → Fin p × Fin p) (R : ℝ) :
    ∑ i,markSize (headArr Y j) R i ^2 ≤
      (R * Fintype.card ι * mu n p)^2 * coreBound n p M := by
  have s (i : Fin n) : markSize (headArr Y j) R i ^2 ≤
      R^2 * (Fintype.card ι * ∑ r,headArr Y j r i ^2) := by
    rw [markSize,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    simpa only [one_pow,one_mul,sum_const,card_univ,nsmul_eq_mul,mul_one,sq_abs] using
      sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ)) (fun r => |headArr Y j r i|)
  refine (sum_le_sum (fun i _ => s i)).trans ?_
  rw [←mul_sum,←mul_sum,sum_comm]
  have e := sum_le_sum (s:=univ) (fun r _ => head_sum reg j r)
  rw [sum_const,card_univ,nsmul_eq_mul] at e
  linarith only [mul_le_mul_of_nonneg_left e (show 0 ≤ R^2*Fintype.card ι by positivity)]

end HD44.Six.MarkLF
