import SelfNormalized.Section835Actual
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
variable {n p : ℕ} {A B C D H K r s t δ : ℝ}
set_option maxHeartbeats 1900000

open Base
variable {ν : ProbabilityMeasure ℝ} {x : Rows n p} {J : Finset (Fin p)}
variable {b e f h F : ℝ} {E : Set (Fin n → ℝ)}

/-- A uniform comparison even when the tested level and the shift
are recomputed from the same draw. -/
theorem charge_variable (a : discardCost ν J x t ≤ b)
    (bad : (sample ν n).real E ≤ e)
    (z N : (Fin n → ℝ) → ℝ)
    (guard : ∀ w ∉ E, t + N w ≤ z w) :
    (sample ν n).real {w | ∃ j ∈ Jᶜ, z w < component (draw x w) j + N w} ≤ b+e := by
  let Q := fun j => {w | t < component (draw x w) j}
  have inc : {w | ∃ j ∈ Jᶜ, z w < component (draw x w) j + N w} ⊆
      (⋃ j ∈ Jᶜ, Q j) ∪ E := by
    rintro w ⟨j,hj,hit⟩
    by_cases ex : w ∈ E
    · exact Or.inr ex
    exact Or.inl (Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
      ⟨hj,lt_of_add_lt_add_right ((guard w ex).trans_lt hit)⟩⟩)
  exact (measureReal_mono inc).trans ((measureReal_union_le ..).trans
    (add_le_add ((measureReal_biUnion_finset_le ..).trans a) bad))

theorem charge_band (a : discardCost ν J x t ≤ b)
    (bad : (sample ν n).real E ≤ e) (fp : 0 < f)
    (z N : (Fin n → ℝ) → ℝ)
    (bel : ∀ w ∉ E, |z w| ≤ h ∧ |N w| ≤ h/2)
    (room : 3*h ≤ 2*f*(s-t)) :
    (sample ν n).real {w | ∃ j ∈ Jᶜ,
      s+z w/f < component (draw x w) j + N w/f} ≤ b+e := by
  refine charge_variable a bad (fun w => s+z w/f) (fun w => N w/f) ?_
  intro w hw
  obtain ⟨b₁,b₂⟩ := bel w hw
  apply le_of_mul_le_mul_right _ fp
  rw [add_mul,add_mul,div_mul_cancel₀ _ fp.ne',div_mul_cancel₀ _ fp.ne']
  linarith only [(abs_le.mp b₁).1,(abs_le.mp b₂).2,room]

/-- A joint failure of the two tests is charged only once by using
the common lower envelope. No probability of a union over levels. -/
theorem charge_both (a : discardCost ν J x t ≤ b)
    (bad : (sample ν n).real E ≤ e) (fp : 0 < f)
    (z : Bool → (Fin n → ℝ) → ℝ) (N : (Fin n → ℝ) → ℝ)
    (bel : ∀ w ∉ E, (∀ i, |z i w| ≤ h) ∧ |N w| ≤ h/2)
    (room : 3*h ≤ 2*f*(s-t)) :
    (sample ν n).real {w | ∃ i, ∃ j ∈ Jᶜ,
      s+z i w/f < component (draw x w) j + N w/f} ≤ b+e := by
  classical
  let l := fun _ : Fin n → ℝ => -h
  have bound (w) (hw : w ∉ E) : |l w| ≤ h ∧ |N w| ≤ h/2 := by
    have hn := le_trans (abs_nonneg _) ((bel w hw).1 false)
    exact ⟨by simp [l,abs_of_nonneg hn],(bel w hw).2⟩
  let low := fun w => s+l w/f
  let Z := fun w => if w ∈ E then min (s+z false w/f) (s+z true w/f) else low w
  refine le_trans (measureReal_mono ?_) (charge_variable a bad Z (fun w => N w/f) ?_)
  · rintro w ⟨i,j,hj,hit⟩
    refine ⟨j,hj,lt_of_le_of_lt ?_ hit⟩
    unfold Z
    split_ifs with hw
    · cases i
      · exact min_le_left ..
      · exact min_le_right ..
    · exact add_le_add le_rfl (div_le_div_of_nonneg_right (abs_le.mp ((bel w hw).1 i)).1 fp.le)
  · intro w hw
    rw [show Z w = s + -h/f by simp [Z,hw,low,l]]
    have b₂ := (bound w hw).2
    apply le_of_mul_le_mul_right _ fp
    rw [add_mul,add_mul,div_mul_cancel₀ _ fp.ne',div_mul_cancel₀ _ fp.ne']
    linarith only [(abs_le.mp b₂).2,room]
#print axioms charge_both
end OrdinaryWildThreeHalves.Calibration.Endpoints
