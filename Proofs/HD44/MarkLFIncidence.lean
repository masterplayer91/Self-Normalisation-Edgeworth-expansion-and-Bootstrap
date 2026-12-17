import HD44.MarkLFTaylorSplit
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

open Counts.SparseRank (fitLinear)

variable {c₀ g τ : ℝ}

def multiplicity (j : ι → Fin p × Fin p) (r : Fin p) : ℝ :=
  ∑ s,((if (j s).1 = r then (1:ℝ) else 0)+(if (j s).2 = r then (1:ℝ) else 0))

theorem fee_eq (Y : Rows n p) (j : ι → Fin p × Fin p) :
    labelFee Y j = ∑ r, columnCost Y r * multiplicity j r := by
  unfold multiplicity labelFee
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=univ) (f:=fun (r:Fin p) (i:ι) =>
    columnCost Y r * ((if (j i).1 = r then (1:ℝ) else 0)+(if (j i).2 = r then 1 else 0)))]
  simp [mul_add,sum_add_distrib]

def budget (Y : Rows n p) (I : Finset (Fin p)) (ρ : Fin p → ℝ) (M : ℝ) :=
  (I.card:ℝ)^4 * goalRate n p + (4+2*M)^2*∑ r,columnCost Y r*ρ r

theorem budget_ge (Y : Rows n p) (I : Finset (Fin p)) {ρ : Fin p → ℝ}
    (rp : ∀ r,0 ≤ ρ r) (M : ℝ) :
    (I.card:ℝ)^4 * goalRate n p ≤ budget Y I ρ M :=
  le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sum_nonneg fun i _ => mul_nonneg (cc_nn Y i) (rp i)))

theorem incidence_charge {q : ι → ℕ} {ρ : Fin p → ℝ}
    (Y : Rows n p) (I : Finset (Fin p)) (M : ℝ)
    (z : ι → ℂ) (j : ∀ i,Fin (q i) → Fin p × Fin p)
    (bp : 0 ≤ B) (inc : ∀ r, ∑ i,‖z i‖ * multiplicity (j i) r ≤ B*ρ r) :
    ∑ i,‖z i‖*((4+2*M)^2*labelFee Y (j i)) ≤ B*budget Y I ρ M := by
  simp_rw [fee_eq,mul_sum]
  rw [sum_comm]
  have h (r : Fin p) :
      ∑ i,‖z i‖*((4+2*M)^2*(columnCost Y r*multiplicity (j i) r)) ≤
        B*((4+2*M)^2*(columnCost Y r*ρ r)) := by
    have e := mul_le_mul_of_nonneg_left (inc r)
      (mul_nonneg (sq_nonneg (4+2*M)) (cc_nn Y r))
    rw [mul_sum] at e
    convert e using 1
    · apply sum_congr rfl; intros; ring
    · ring
  refine (sum_le_sum (fun r _ => h r)).trans ?_
  rw [←mul_sum,←mul_sum]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (mul_nonneg (by positivity) goal_pos.le)) bp

end HD44.Six.MarkLF
