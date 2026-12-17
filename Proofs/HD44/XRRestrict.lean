import HD44.XModel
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


open TrialPoly (Coord covar)
variable {α β : Type} [Fintype α] [Fintype β] {k : ℕ} {R e : ℝ}
variable {c : ℂ} {L g : Slot p → ℂ} {Q h : Slot p → Slot p → ℂ}
variable {g₀ : Coord p → ℂ} {h₀ : Coord p → Coord p → ℂ}

theorem coeff_mass {w : Tuple p → ℂ} (m : ∑ t, ‖w t‖ ≤ B) :
    (∑ s, ‖w (.inl ![s])‖) ≤ B ∧ (∑ s, ∑ j, ‖w (.inr (.inl ![s,j]))‖) ≤ B := by
  let v : Slot p ≃ (Fin 1 → Slot p) :=
    ⟨fun s => ![s],fun u => u 0,fun _ => rfl,fun u => by funext i; fin_cases i; rfl⟩
  let w₂ : Slot p × Slot p ≃ (Fin 2 → Slot p) :=
    ⟨fun i => ![i.1,i.2],fun u => (u 0,u 1),fun _ => rfl,fun u => by
      funext i; fin_cases i <;> rfl⟩
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,
    ←Equiv.sum_comp v,←Equiv.sum_comp w₂,Fintype.sum_prod_type] at m
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans m,
    ((le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_left (by positivity))).trans m⟩

namespace Row
theorem sum_cov {γ : Type} [AddCommMonoid γ] (z : Slot p → γ) :
    (∑ s, if isCov s then z s else 0) = ∑ i,z (covar i) := by
  rw [←Equiv.sum_comp (encode (p:=p)).symm]
  simp [SlotCode,Fintype.sum_sum_type,encode,covar,isCov]

theorem sum_cov2 {γ : Type} [AddCommMonoid γ] (z : Slot p × Slot p → γ) :
    (∑ s, if isCov s.1 ∧ isCov s.2 then z s else 0) =
      ∑ i : Coord p × Coord p,z (covar i.1,covar i.2) := by
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  rw [←sum_cov (fun i => ∑ j, z (i,covar j))]
  apply sum_congr rfl
  intro i _
  by_cases h : isCov i
  · simpa only [h,true_and,if_true] using sum_cov (fun j => z (i,j))
  · simp [h]

theorem single_one (i : Slot p) : SingleThird ![i] ↔ isThird i := by
  simp [SingleThird,Fin.exists_fin_one,Fin.forall_fin_one]

theorem single_two (i j : Slot p) (st : SingleThird ![i,j]) :
    SingleThird ![i] ∨ SingleThird ![j] := by
  obtain ⟨u,h,_⟩ := st
  rw [single_one,single_one]
  fin_cases u
  · exact Or.inl h
  · exact Or.inr h

theorem lift_l1 {f : β → α} {A : α → Prop}
    (cov : ∀ z : α → ℝ, (∑ s, if A s then z s else 0) = ∑ i,z (f i))
    {g : α → ℂ} (gm : ∑ i, ‖g i‖ ≤ H) :
    ∑ i, ‖g (f i)‖ ≤ H := by
  rw [←cov (fun s => ‖g s‖)]
  refine le_trans (sum_le_sum fun s _ => ?_) gm
  split_ifs <;> simp

theorem l1_close {w y : α → ℂ} (hn : 0 ≤ H) (ep : 0 ≤ e) (eu : e ≤ 1)
    (m : ∑ i, ‖w i‖ ≤ H) (a : ∑ i, ‖w i - y i‖ ≤ H*e^2) :
    ∑ i, ‖y i‖ ≤ 2*H := by
  have h (i) : ‖y i‖ ≤ ‖w i‖ + ‖w i - y i‖ := by
    simpa [add_sub_cancel] using norm_sub_le (w i) (w i-y i)
  refine (sum_le_sum fun i _ => h i).trans ?_
  rw [sum_add_distrib]
  linarith only [m,a,mul_le_mul_of_nonneg_left (pow_le_one₀ ep eu (n:=2)) hn]
end Row

end HD44.Six.Counts.SparseRank.Pop
