import HD44.FittedPhase
import HD44.MultiplierSlots
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2500000
variable {n p m k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w A B J H T : ℝ} {P : RowLaw p}
namespace Uniform
open scoped Classical
variable {x y q D N h : ℝ}

namespace Cubic
open Wild45 (Weight phase setAt W₁ W₂)
variable {ι : Type} [Fintype ι] {ν : ProbabilityMeasure ℝ}

set_option linter.unusedSectionVars false

open Mill Correction
open Counts.SparseRank (noiseSlot)
variable [NeZero n] [NeZero p] {Y : Rows n p} {S : Finset (Fin n)}
  {r t : ι → ℝ} {u v α w : Vec n}

/-- A missing slot is the constant one, allowing all degrees through three. -/
abbrev Labels (ι : Type) (p : ℕ) := ι → Fin 3 → Option (Fin p × Fin p)
variable {l : Labels ι p}

def coefY (Y : Rows n p) : Option (Fin p × Fin p) → Fin n → ℝ
  | none => fun _ => 0
  | some (j,k) => fun i => Correction.z Y j i * Correction.z Y k i
def arr (Y : Rows n p) (l : Labels ι p) : Tensor ι n :=
  fun j d => coefY Y (l j d)

def atomValue (Y : Rows n p) (w : Vec n) : Option (Fin p × Fin p) → ℝ
  | none => 1
  | some (j,k) => noiseSlot Y w j k

def realized (Y : Rows n p) (l : Labels ι p) (w : Vec n) : Base ι :=
  fun j d => atomValue Y w (l j d)

def col (Y : Rows n p) (j : Fin p) (i : Fin n) :=
  Dsize n p * (Correction.z Y j i)^2 / 2

theorem col_nn (Y : Rows n p) (j : Fin p) (i : Fin n) : 0 ≤ col Y j i :=
  div_nonneg (mul_nonneg (zero_le_one.trans size_lb) (sq_nonneg _)) (by norm_num)

theorem col_cap (Y : Rows n p) (j : Fin p) (i : Fin n) : col Y j i ≤ 1/2 := by
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  unfold col Correction.z
  rw [mul_pow]
  unfold trim core
  split
  · norm_num
  next h =>
    have a := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt h) 2
    rw [sq_abs] at a
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left a (sq_nonneg (mu n p))) dp.le) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
    unfold HD44.Six.cutoff mu
    rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
    apply le_of_eq
    field_simp
    ring

theorem col_sum (en : Energy Y) (j : Fin p) : ∑ i,col Y j i ≤ Dsize n p^2 := by
  unfold col
  rw [← sum_div, ← mul_sum]
  have dp := zero_lt_one.trans_le (size_lb (n:=n) (p:=p))
  linarith [mul_le_mul_of_nonneg_left (en j) dp.le]

theorem slot_budget (cp : 0 ≤ C) (e : ∀ j, ∑ i ∈ S, (Correction.z Y j i)^2 ≤ C)
    (l : Labels ι p) (j : ι) (d : Fin 3) :
    ∑ i ∈ S, |arr Y l j d i| ≤ C := by
  unfold arr
  cases l j d with
  | none => simpa [coefY] using cp
  | some xy =>
    have b (i : Fin n) : |coefY Y (some xy) i| ≤
        ((Correction.z Y xy.1 i)^2 + (Correction.z Y xy.2 i)^2)/2 := by
      simp only [coefY,abs_mul]
      nlinarith [sq_nonneg (|Correction.z Y xy.1 i| - |Correction.z Y xy.2 i|),
        sq_abs (Correction.z Y xy.1 i),sq_abs (Correction.z Y xy.2 i)]
    refine (sum_le_sum (fun i _ => b i)).trans ?_
    rw [← sum_div,sum_add_distrib];linarith [e xy.1,e xy.2]

theorem col_selected (h : ∀ j, ∑ i ∈ S,col Y j i ≤ 4*Dsize n p) (l : Labels ι p) :
    ∀ j d, ∑ i ∈ S,|arr Y l j d i| ≤ 8 := by
  refine slot_budget (by norm_num) ?_ l
  intro j
  have h' := h j
  unfold col at h'
  rw [← sum_div,← mul_sum] at h'
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le (size_lb (n:=n) (p:=p)))
  linarith

def splice (S : Finset (Fin n)) (w v : Vec n) : Vec n := fun i => if i ∈ S then v i else w i

def baseY (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n)) (w : Vec n) :=
  realized Y l (splice S w 0)

theorem shift_scatter (Y : Rows n p) (S : Finset (Fin n)) (w v : Vec n) (j k : Fin p) :
    noiseSlot Y (splice S w v) j k = noiseSlot Y (splice S w 0) j k +
      ∑ i ∈ S, coefY Y (some (j,k)) i * (v i)^2 := by
  unfold noiseSlot
  rw [← sub_eq_iff_eq_add', ← mul_sub,sub_sub_sub_cancel_right]
  unfold gram weighted
  rw [←sum_sub_distrib,mul_sum]
  conv_rhs => rw [show S = univ.filter (fun i => i ∈ S) by simp]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ S <;> simp [splice,h,coefY,Correction.z]
  ring

theorem splice_slots (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n)) (w v : Vec n) :
    realized Y l (splice S w v) = slots (arr Y l) (baseY Y l S w) S v := by
  funext j d
  unfold slots baseY realized arr
  cases l j d with
  | none => simp [atomValue,coefY]
  | some t => exact shift_scatter Y S w v t.1 t.2

end Cubic
end Uniform
end HD44.Six
