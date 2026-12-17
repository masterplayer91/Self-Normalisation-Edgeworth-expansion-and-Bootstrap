import HD44.XSlots
import HD44.XRUniform
import HD44.XRGraded
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical ContDiff
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
open Uniform.Cubic (On selectSigns select_abs signDir extendI len pair)
open TrialPoly (Coord Arr entryD innerBall ball_meas)
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
variable {n p m k l : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {F : Mat p} {q a t η M κ K b ρ T A L U V R C H G B Z E J : ℝ} {j : Fin p}
variable {I : Finset (Fin p)} {X : Rows n p} {s θ d z : Vec p} {x v : I → ℝ}
variable {ι : Type} [Fintype ι]

open TrialPoly (covar)
variable {α : Fin p → ℂ} {β : Slot p → ℂ} {j' : ι → Slot p} {w : ι → ℂ}


def carrierWave (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) :=
  Complex.exp ((n:ℂ)*quadSigma P n α)
def pairRow (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (β : Slot p → ℂ) :=
  let X := raw n α
  let F := fun X => (Uniform.Cubic.Weighted.transform (P:Measure (Vec p)) X
    (mark P n β 2) (mark P n β 3) (mark P n β 4))^n
  (F X+F (-X))/2
def pureMark (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (j : ι → Slot p) (w : ι → ℂ) :=
  qMark univ (row0 P n α) (fun i => row1 P n α (j i))
    (fun i l => row2 P n α (j i) (j l)) w
def thirdMark (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (j : ι → Slot p) (w : ι → ℂ) :=
  qMark univ 0 (fun i => rowU P n α (j i)) (fun i l => rowV P n α (j i) (j l)) w
def LowJets (P : RowLaw p) (n : ℕ) (α : Fin p → ℂ) (u : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 3 → ∀ (j : ι → Slot p) (w : ι → ℂ),
    (∀ i, ‖w i‖ ≤ 1) →
    ‖pairRow P n α (High.collect j w) - carrierWave P n α *
      (pureMark P n α j w + thirdMark P n α j w)‖ ≤ ‖carrierWave P n α‖*scalarCost*u^4 ∧
    ‖pureMark P n α j w - 1‖ ≤ 11*u^2 ∧ ‖thirdMark P n α j w‖ ≤ 2*u^3

theorem raw_neg (n : ℕ) (α : Fin p → ℂ) : raw n (-α) = -raw n α := by
  ext x : 1
  simp only [raw,Pi.neg_apply,neg_mul,sum_neg_distrib]

theorem low_jets (mn : 0 ≤ M) (lh : 3 ≤ L) :
    ∃ B : ℝ, 1 ≤ B ∧ ∃ τ : ℝ, 0 < τ ∧ ∀ (n p : ℕ) [NeZero n] [NeZero p],
    goalRate n p < τ → ∀ P : RowLaw p, standardRows P → Sixth (P:Measure (Vec p)) M →
    ∀ I : Finset (Fin p), I.Nonempty → I.card ≤ order n p →
    ∀ α : Fin p → ℂ, ∑ i, ‖α i‖ ≤ L*I.card →
    LowJets P n α (B*exp ((I.card:ℝ)/4)*eps n p) := by
  obtain ⟨B,bo,τ,tp,tu⟩ := row_uniform mn (show 1 ≤ L by linarith)
  refine ⟨B,bo,τ,tp,?_⟩
  intro n p _ _ rate P std mom I ne ko α ha ι _ hc j w hw
  let β := High.collect j w
  have hb : (∑ s, ‖β s‖) ≤ 3 := by
    have c : (Fintype.card ι:ℝ) ≤ 3 := by exact_mod_cast hc
    exact (High.collect_norm hw).trans (by simpa only [mul_one] using c)
  obtain ⟨ul,ru,small,six,err,me,ha',hs,yo⟩ := tu n p rate P std mom I ne ko α β ha hb
  have ko' : 1 ≤ (I.card:ℝ) := by exact_mod_cast ne.card_pos
  have l : 3 ≤ L*I.card := lh.trans (le_mul_of_one_le_right (by linarith) ko')
  have bound : rowCost M * (L*I.card) * mu n p ≤ 1/2 := ru.trans (by norm_num)
  obtain ⟨t,g,_⟩ := raw_graded n mn mom (by linarith : 1 ≤ L*I.card) ha (hb.trans l) bound
  obtain ⟨t',g',_⟩ := raw_graded n mn mom (by linarith : 1 ≤ L*I.card)
    (show ∑ i, ‖(-α) i‖ ≤ L*I.card by simpa using ha) (hb.trans l) bound
  rw [raw_neg] at g'
  have ev (d : ℕ) : expect (P:Measure (Vec p)) (mark P n β d) = 0 :=
    (expect_eq (mark_int _ _ _ _)).trans (mark_mean _ _ _ _)
  have up : 0 < B*exp ((I.card:ℝ)/4)*eps n p :=
    mul_pos (mul_pos (by linarith) (exp_pos _)) eps_pos
  have pc := raw_scalar (R:=rawMark n β 2) g g' (ev _) (ev _) (ev _)
    (fun x => by rw [mark_eq,sub_add_cancel]) up ul
    small six err me ha' hs yo
  have eq : Uniform.Cubic.Weighted.a3 (P:Measure (Vec p)) (raw n α) (mark P n β 2) (mark P n β 3) =
      expect (P:Measure (Vec p)) (fun x => raw n α x^3/6 + raw n α x * mark P n β 2 x) := by
    rw [Uniform.Cubic.Weighted.a3,←expect_eq g.symbols.2.2.1.1]
    simp only [Uniform.Cubic.Weighted.p3,E_add,ev,add_zero]
  dsimp only at pc
  rw [eq] at pc
  unfold pureMark thirdMark
  rw [←model_blend,←odd_blend]
  exact pc

end HD44.Six.Counts.SparseRank.Pop
