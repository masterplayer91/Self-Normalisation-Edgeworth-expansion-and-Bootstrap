import HD44.ResampleBlock
import HD44.FittedDecay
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

variable {l : Labels ι p} {hw : Weight ν} {b : Base ι} {a : Tensor ι n}
  {Ω : Type} [MeasurableSpace Ω] {X : Ω → Vec n}

def within (B : ℝ) (b : Base ι) : Prop := ∀ j d, |b j d| ≤ B
def chart (Y : Rows n p) (l : Labels ι p) (B : ℝ) :=
  {w : Vec n | within B (realized Y l w)}

def signal (Y : Rows n p) (l : Labels ι p) (r t : ι → ℝ) (u w : Vec n) : ℂ :=
  Complex.exp (pair (poly r (realized Y l w))
    ((∑ i, u i * w i) + poly t (realized Y l w)))

def withinCost (B : ℝ) (r : ι → ℝ) := exp ((∑ j, |r j|)*B^3)

theorem bounded_poly (_bp : 0 ≤ B) (d : within B b) (r : ι → ℝ) :
    |poly r b| ≤ (∑ j,|r j|)*B^3 := by
  rw [poly,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  rw [abs_mul,Finset.abs_prod]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  exact (prod_le_prod (fun i _ => abs_nonneg _) (fun i _ => d j i)).trans_eq (by simp)

theorem bound_exp (bp : 0 ≤ B) (d : within B b) (r : ι → ℝ) (y : ℝ) :
    ‖Complex.exp (pair (poly r b) y)‖ ≤ withinCost B r := by
  rw [Complex.norm_exp,withinCost]
  apply exp_le_exp.mpr
  simpa [pair] using (le_abs_self _).trans (bounded_poly bp d r)

theorem selected_move (sel : ∀ j d, ∑ i ∈ S, |a j d i| ≤ 8)
    (good : ∀ i, |v i| ≤ 4) (b : Base ι) (j : ι) (d : Fin 3) :
    |slots a b S v j d - b j d| ≤ 128 := by
  rw [slots,add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ S, |a j d i| * 4^2 := by
      apply sum_le_sum
      intro i _
      rw [abs_mul,abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (good i) 2)
        (abs_nonneg _)
    _ ≤ 128 := by rw [← sum_mul];linarith [sel j d]

theorem bounded_slots (sel : ∀ j d, ∑ i ∈ S, |a j d i| ≤ 8)
    (good : ∀ i, |v i| ≤ 4) (d : within B b) :
    within (B+128) (slots a b S v) := by
  intro j l
  linarith [(abs_sub_abs_le_abs_sub (slots a b S v j l) (b j l)).trans
    (selected_move sel good b j l),d j l]

theorem chart_base (sel : ∀ j d, ∑ i ∈ S, |arr Y l j d i| ≤ 8)
    (good : ∀ i, |v i| ≤ 4) (h : splice S w v ∈ chart Y l B) :
    within (B+128) (baseY Y l S w) := by
  change within B (realized Y l (splice S w v)) at h
  rw [splice_slots] at h
  intro j d
  have t := selected_move sel good (baseY Y l S w) j d
  rw [abs_sub_comm] at t
  linarith [(abs_sub_abs_le_abs_sub _ _).trans t,h j d]

theorem realized_meas (Y : Rows n p) (l : Labels ι p) :
    Measurable (realized Y l) := by
  apply measurable_pi_lambda
  intro j
  apply measurable_pi_lambda
  intro d
  unfold realized
  cases l j d with
  | none => exact measurable_const
  | some z => simp only [atomValue,noiseSlot,gram,weighted]; fun_prop

theorem within_meas (B : ℝ) : MeasurableSet {x : Base ι | within B x} := by
  simp only [within,Set.setOf_forall]
  exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun d =>
    measurableSet_le (by fun_prop) measurable_const

theorem chart_meas (Y : Rows n p) (l : Labels ι p) (B : ℝ) :
    MeasurableSet (chart Y l B) := (within_meas B).preimage (realized_meas Y l)

theorem signal_meas (Y : Rows n p) (l : Labels ι p) (r t : ι → ℝ) (u : Vec n) :
    Measurable (signal Y l r t u) := by
  have m := realized_meas Y l
  unfold signal pair poly
  fun_prop

theorem base_meas (Y : Rows n p) (l : Labels ι p) (S : Finset (Fin n)) :
    Measurable (baseY Y l S) :=
  (realized_meas Y l).comp ((splice_meas S).comp (measurable_id.prodMk measurable_const))

end Cubic
end Uniform
end HD44.Six
