import HD44.XModel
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

variable {E Ω ι : Type} [MeasurableSpace Ω] [MeasurableSpace E]
variable {μ : Measure Ω} [IsFiniteMeasure μ] {f g : Ω → ℂ}
variable {A B C H R U X Y L : ℝ} {n p : ℕ}
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport WildCountSupport.PopulationAssembly WildCountSupport.ProjectionSummation
open Mill GaussianPair Correction Osc.Cubic.Observed
variable {l N : ℕ} [NeZero p]
namespace HighSum
variable {c : ℂ} {L : Slot p → ℂ} {Q : Slot p → Slot p → ℂ}
    {M : ∀ (ι : Type) [Fintype ι], (ι → Slot p) → ℂ}
    {w : Fin l → Tuple p} {v : Tuple p → ℂ}

def OnlySmall (c : ℂ) (L : Slot p → ℂ) (Q : Slot p → Slot p → ℂ)
    (M : ∀ (ι : Type) [Fintype ι], (ι → Slot p) → ℂ)
    (N : ℕ) (R C : ℝ) : Prop :=
  ∀ (ι : Type) [Fintype ι], Fintype.card ι ≤ 3*N → ∀ j : ι → Slot p,
      let B := R*exp (C*Fintype.card ι)
      (univ = (∅ : Finset ι) → ‖M ι j - c‖ ≤ B) ∧
      (∀ i, univ = {i} → ‖M ι j - L (j i)‖ ≤ B) ∧
      (∀ i l, univ = {i,l} → i ≠ l → ‖M ι j - (Q (j i) (j l)+ Q (j l) (j i))‖ ≤ B) ∧
      (3 ≤ Fintype.card ι → ‖M ι j‖ ≤ B)

def single (L : Slot p → ℂ) (Q : Slot p → Slot p → ℂ) : Tuple p → ℂ
  | .inl b => L (b 0)
  | .inr (.inl b) => Q (b 0) (b 1) + Q (b 1) (b 0)
  | .inr (.inr _) => 0

def paired (Q : Slot p → Slot p → ℂ) : Tuple p → Tuple p → ℂ
  | .inl b, .inl d => Q (b 0) (d 0) + Q (d 0) (b 0)
  | _, _ => 0

def approx (c : ℂ) (L : Slot p → ℂ) (Q : Slot p → Slot p → ℂ) :
    (l : ℕ) → (Fin l → Tuple p) → ℂ
  | 0, _ => c
  | 1, w => single L Q (w 0)
  | 2, w => paired Q (w 0) (w 1)
  | _+3, _ => 0

abbrev Marks (w : Fin l → Tuple p) := Σ j, Fin (arity (w j))

theorem marks_bounds (w : Fin l → Tuple p) :
    l ≤ Fintype.card (Marks w) ∧ Fintype.card (Marks w) ≤ 3*l := by
  simp only [Marks,Fintype.card_sigma,Fintype.card_fin]
  constructor
  · simpa using sum_le_sum (s:=univ) (fun i _ => arity_pos (w i))
  · simpa [Nat.mul_comm] using sum_le_sum (s:=univ) (fun i _ => arity_le (w i))

theorem marks_one (a : Tuple p) :
    Fintype.card (Marks (fun _ : Fin 1 => a)) = arity a := by
  simp [Marks,Fintype.card_sigma]

theorem marks_two (a b : Tuple p) :
    Fintype.card (Marks ![a,b]) = arity a + arity b := by
  simp [Marks,Fintype.card_sigma,Fin.sum_univ_two]

theorem univ_single {α : Type} [Fintype α] (i : α) (h : Fintype.card α = 1) :
    univ = {i} := by
  exact (eq_of_subset_of_card_le (subset_univ _) (by simp [h])).symm

theorem univ_double {α : Type} [Fintype α] (i j : α) (h : Fintype.card α = 2) (e : i ≠ j) :
    univ = {i,j} := by
  exact (eq_of_subset_of_card_le (subset_univ _) (by simp [h,e])).symm

theorem close_one (hn : 3 ≤ N) (hm : OnlySmall c L Q M N R C) (a : Tuple p) :
    let w := fun _ : Fin 1 => a
    ‖M _ (place w) - single L Q a‖ ≤ R * exp (C * Fintype.card (Marks w)) := by
  have h := hm _ ((marks_bounds (fun _ : Fin 1 => a)).2.trans
    (Nat.mul_le_mul_left _ (show 1 ≤ N by omega))) (place (fun _ : Fin 1 => a))
  rcases a with b|b|b
  · let i : Marks (fun _ : Fin 1 => (.inl b : Tuple p)) := ⟨0,⟨0,by simp [arity]⟩⟩
    exact h.2.1 i (univ_single i (by rw [marks_one]; rfl))
  · let i : Marks (fun _ : Fin 1 => (.inr (.inl b) : Tuple p)) := ⟨0,⟨0,by simp [arity]⟩⟩
    let j : Marks (fun _ : Fin 1 => (.inr (.inl b) : Tuple p)) := ⟨0,⟨1,by simp [arity]⟩⟩
    have e : i ≠ j := by simp [i,j]
    exact h.2.2.1 i j (univ_double i j (by rw [marks_one]; rfl) e) e
  · simp only [single,sub_zero]
    exact h.2.2.2 (by rw [marks_one]; exact le_rfl)
end HighSum

end HD44.Six.Counts.SparseRank.Pop
