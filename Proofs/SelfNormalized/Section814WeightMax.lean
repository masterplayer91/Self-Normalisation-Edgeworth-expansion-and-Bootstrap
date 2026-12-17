/-
  Half-sample crossing over the bootstrap weights for the maximum (GAP 5 fix, part 3).
  The crossing of the maximum statistic is reduced to per-column crossings on retained columns
  (each charged by `colCross_le`), a fixed-margin gate on the width and the lifted shift,
  and exceedance of non-retained columns at the lowered level `s − 2ω₀`.
-/
import SelfNormalized.Section814WeightCross

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- The column statistic of the resample in lift coordinates. -/
theorem column_eq_lin (y : Rows n p) (w : Vec n) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2) :
    column (resample y w) j = linW (colA y j) w / Real.sqrt (1 + quadQ (colA y j) w) := by
  rw [column_resample_eq]
  set D := ∑ i, dev y i j ^ 2 with hDd
  have hsD : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD
  have hnum : numer y w j = Real.sqrt D * linW (colA y j) w := by
    unfold numer linW colA
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    field_simp
    ring
  have hq : quadr y w j = D * (1 + quadQ (colA y j) w) := by
    unfold quadr quadQ colA
    simp only [← hDd]
    rw [mul_add, mul_one, mul_sum]
    have e : ∀ i, D * ((dev y i j / Real.sqrt D) ^ 2 * (w i ^ 2 - 1)) =
        w i ^ 2 * dev y i j ^ 2 - dev y i j ^ 2 := fun i => by
      rw [div_pow, Real.sq_sqrt hD.le]; field_simp; ring
    simp only [e, sum_sub_distrib]
    ring
  rw [hnum, hq, Real.sqrt_mul hD.le, mul_div_mul_left _ _ hsD.ne']

/-- **Reduction of the maximum crossing to columns.** -/
theorem maxCross_le [NeZero p] (μ : Measure (Vec n)) [IsFiniteMeasure μ] (y : Rows n p)
    (T : Finset (Fin p)) (g V : Vec n → ℝ) (s ω₀ : ℝ) :
    μ.real {w | |score (resample y w) + g w - s| ≤ V w} ≤
      μ.real {w | ω₀ < V w} + μ.real {w | ω₀ < |g w|} +
      ∑ j ∈ T, μ.real {w | |column (resample y w) j + g w - s| ≤ V w ∧ V w ≤ ω₀ ∧ |g w| ≤ ω₀} +
      μ.real {w | ∃ j ∉ T, s - 2 * ω₀ ≤ column (resample y w) j} := by
  set E₁ := {w : Vec n | ω₀ < V w}
  set E₂ := {w : Vec n | ω₀ < |g w|}
  set F := fun j => {w : Vec n | |column (resample y w) j + g w - s| ≤ V w ∧ V w ≤ ω₀ ∧ |g w| ≤ ω₀}
  set E₄ := {w : Vec n | ∃ j ∉ T, s - 2 * ω₀ ≤ column (resample y w) j}
  have hsub : {w | |score (resample y w) + g w - s| ≤ V w} ⊆
      ((E₁ ∪ E₂) ∪ ⋃ j ∈ T, F j) ∪ E₄ := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    by_cases h1 : ω₀ < V w
    · exact Or.inl (Or.inl (Or.inl h1))
    by_cases h2 : ω₀ < |g w|
    · exact Or.inl (Or.inl (Or.inr h2))
    push_neg at h1 h2
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' univ_nonempty (column (resample y w))
    have hsc : score (resample y w) = column (resample y w) j := hj
    rw [hsc] at hw
    by_cases hT : j ∈ T
    · refine Or.inl (Or.inr ?_)
      simp only [Set.mem_iUnion]
      exact ⟨j, hT, hw, h1, h2⟩
    · refine Or.inr ⟨j, hT, ?_⟩
      have k1 := (abs_le.mp hw).1
      have k2 := le_abs_self (g w)
      show s - 2 * ω₀ ≤ column (resample y w) j
      linarith
  calc _ ≤ μ.real (((E₁ ∪ E₂) ∪ ⋃ j ∈ T, F j) ∪ E₄) := measureReal_mono hsub
    _ ≤ μ.real ((E₁ ∪ E₂) ∪ ⋃ j ∈ T, F j) + μ.real E₄ := measureReal_union_le _ _
    _ ≤ (μ.real (E₁ ∪ E₂) + μ.real (⋃ j ∈ T, F j)) + μ.real E₄ :=
        add_le_add_right (measureReal_union_le _ _) _
    _ ≤ ((μ.real E₁ + μ.real E₂) + ∑ j ∈ T, μ.real (F j)) + μ.real E₄ :=
        add_le_add_right (add_le_add (measureReal_union_le _ _)
          (measureReal_biUnion_finset_le _ _)) _

/-- The per-column event of `maxCross_le` in lift coordinates. -/
theorem colEvent_eq (y : Rows n p) (j : Fin p) (hD : 0 < ∑ i, dev y i j ^ 2)
    (α β : Vec n) (V : Vec n → ℝ) (s ω₀ : ℝ) :
    {w | |column (resample y w) j + liftSum α β w - s| ≤ V w ∧ V w ≤ ω₀ ∧
        |liftSum α β w| ≤ ω₀} =
      {w | |linW (colA y j) w / Real.sqrt (1 + quadQ (colA y j) w) + liftSum α β w - s| ≤ V w ∧
        V w ≤ ω₀ ∧ |liftSum α β w| ≤ ω₀} := by
  ext w; simp only [Set.mem_setOf_eq, column_eq_lin y w j hD]

end Section811
end OrdinaryWildThreeHalves
