import HD44.XHExp
import HD44.XHLink
import HD44.MarkLFLowCut
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace High
variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E] [Fintype ι]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open Mill Correction Osc.Cubic.Observed
variable {P : RowLaw p} {M k r b c d : ℝ}
variable [NeZero n] [NeZero p] {a : Fin p → ℂ}

end High
open Mill Correction Osc.Cubic.Observed

/-- Observed marked transform bound. The quadratic surrogate on the rows
is integrated on a larger Cauchy polydisc than the row defect. -/
theorem inner_high {M : ℝ} (mn : 0 ≤ M) (H L : ℝ) (hn : 1 ≤ H) (ln : 1 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ τ : ℝ, 0 < τ ∧
      ∀ (n p : ℕ) [NeZero n] [NeZero p], goalRate n p < τ →
      ∀ P : RowLaw p, Sixth (P:Measure (Vec p)) M →
      ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
      ∀ a : Fin p → ℂ, (∑ i,‖a i‖) ≤ L*I.card →
      ∀ A : ℝ, 1/2 ≤ A → ‖∫ x,Complex.exp (raw n a x) ∂(P:Measure (Vec p))‖ ≤ A →
      ∀ (ι : Type) [Fintype ι], 4 ≤ Fintype.card ι →
      (Fintype.card ι:ℝ) ≤ H*(I.card*Dsize n p) → ∀ j : ι → Slot p,
        ‖∫ X, Complex.exp (∑ i,raw n a (X i)) *
          ∏ l,(centered P X (j l):ℂ) ∂sample P n‖ ≤
          A^n * exp (C*I.card+C*Fintype.card ι) * goalRate n p := by
  obtain ⟨τ,tp,room⟩ := MarkLF.low_cut 1 1
  refine ⟨High.bill M H L,High.bill_nn mn hn ln,τ,tp,?_⟩
  intro n p _ _ rs P mom I ne io a ha A ap ah ι _ hr sz j
  obtain ⟨kl,kd,ke,_⟩ := room n p rs I ne io
  have kp : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have rp : 1 ≤ (Fintype.card ι:ℝ) := by
    exact_mod_cast (show 1 ≤ Fintype.card ι by omega)
  have h := High.valid (j:=j) mn mom hn ln kp rp kd sz kl ke ha
  have ep := eps_pos (n:=n) (p:=p)
  have bp := zero_lt_one.trans_le (High.base_one mn ln kp)
  have sn := High.spread_nn mn hn ln
  rw [←High.iid_eq]
  refine (High.high_marks (High.raw_bdd n a).ex (High.atSlot_bdd P n j) ap ah
    (High.guard_pos hn) (by positivity) (by positivity) h hr).trans ?_
  exact High.pay mn hn ln kp (by linarith) rp

namespace High

end High
end HD44.Six.Counts.SparseRank.Pop
