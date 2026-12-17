/-
  §8.12 (W7) for the outer experiment on the original rows.
  * `outer_event_reduce`: moving the random shift `H = h₀ + Hc(x)` into the integrand at the
    fixed threshold `u = s - h₀`, the outer decision event `{score x + H x ≤ s}` differs from the
    lifted moved-row orthant `{∀ j, n^{-1/2} Σᵢ origRow u (xᵢ)ⱼ + Hc x ≤ u}` only on
    `{Hc > u}` and the strip `{∃ j, |stat_j - u| ≤ |Hc δ_j|/2 + |u - Hc| δ_j²/2}`.
  * `OuterMovedExpansion` is the named input: the expansion `G_A(u) + C(u)` of that lifted
    moved-row orthant (the moved-row analogue of Thm 2.5, `HighOrderRemainder`, under (M1)).
  * `outer_moved_of_expansion`: with `G_A(s) = a` and the centre `h₀ = C(s)/g(s)` the signed
    coefficient cancels and `|P(score + H ≤ s) - a|` is bounded by the expansion error, the
    two exceptional events, and the shift-back cost `K h₀² + L|h₀|` (`outer_moved` of
    `OuterLevelData`).
-/
import SelfNormalized.Section812OuterLift
import SelfNormalized.Section812Deletion

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- The lifted moved statistic of column `j` at threshold `u`. -/
def outerStat (u : ℝ) (Hc : Rows n p → ℝ) (x : Rows n p) (j : Fin p) : ℝ :=
  (∑ i, origRow u n (x i) j) / Real.sqrt n + Hc x

/-- The strip half-width of column `j`. -/
def outerStrip (u : ℝ) (Hc : Rows n p → ℝ) (x : Rows n p) (j : Fin p) : ℝ :=
  |Hc x * origδ x j| / 2 + |u - Hc x| * origδ x j ^ 2 / 2

theorem outer_col_iff [NeZero p] (x : Rows n p) (c : ℝ) :
    score x ≤ c ↔ ∀ j, column x j ≤ c := by
  unfold score; rw [Finset.sup'_le_iff]; simp

/-- Per-column sandwich at the moved threshold. -/
theorem outer_col_sandwich (x : Rows n p) (j : Fin p) (u : ℝ) (Hc : Rows n p → ℝ) (hn : 0 < n)
    (hu : Hc x ≤ u) :
    (outerStat u Hc x j ≤ u - outerStrip u Hc x j → column x j ≤ u - Hc x) ∧
      (column x j ≤ u - Hc x → outerStat u Hc x j ≤ u + outerStrip u Hc x j) := by
  have hτ : 0 ≤ u - Hc x := by linarith
  obtain ⟨lo, hi⟩ := orig_lift_sandwich x j hτ hn
  have he := origLift_eq x j u hn
  have hstat : outerStat u Hc x j = origL x j - u * origδ x j / 2 + Hc x := by
    unfold outerStat; rw [he]
  have hr1 : Hc x * origδ x j / 2 + (u - Hc x) * origδ x j ^ 2 / 2 ≤ outerStrip u Hc x j := by
    unfold outerStrip
    have a1 : Hc x * origδ x j / 2 ≤ |Hc x * origδ x j| / 2 := by
      have := le_abs_self (Hc x * origδ x j); linarith
    have a2 : (u - Hc x) * origδ x j ^ 2 / 2 = |u - Hc x| * origδ x j ^ 2 / 2 := by
      rw [abs_of_nonneg hτ]
    linarith
  have hr2 : -(Hc x * origδ x j / 2) ≤ outerStrip u Hc x j := by
    unfold outerStrip
    have a1 : -(Hc x * origδ x j / 2) ≤ |Hc x * origδ x j| / 2 := by
      have := neg_abs_le (Hc x * origδ x j); linarith
    have a2 : 0 ≤ |u - Hc x| * origδ x j ^ 2 / 2 := by positivity
    linarith
  constructor
  · intro h; apply lo; rw [hstat] at h; nlinarith
  · intro h; have := hi h; rw [hstat]; nlinarith

/-- **Moving the outer shift into the integrand.** -/
theorem outer_event_reduce [NeZero p] (P : ProbabilityMeasure (Vec p)) (hn : 0 < n)
    (s h₀ : ℝ) (Hc : Rows n p → ℝ) :
    |(sample P n).real {x | score x + (h₀ + Hc x) ≤ s} -
        (sample P n).real {x | ∀ j, outerStat (s - h₀) Hc x j ≤ s - h₀}| ≤
      (sample P n).real {x | s - h₀ < Hc x} +
        (sample P n).real {x | ∃ j, |outerStat (s - h₀) Hc x j - (s - h₀)| ≤
          outerStrip (s - h₀) Hc x j} := by
  set u := s - h₀
  set μ := (sample P n : Measure (Rows n p))
  set A := {x : Rows n p | score x + (h₀ + Hc x) ≤ s}
  set B := {x : Rows n p | ∀ j, outerStat u Hc x j ≤ u}
  set E := {x : Rows n p | u < Hc x} ∪
    {x : Rows n p | ∃ j, |outerStat u Hc x j - u| ≤ outerStrip u Hc x j}
  have hA : ∀ x, x ∈ A ↔ ∀ j, column x j ≤ u - Hc x := fun x => by
    simp only [A, Set.mem_setOf_eq]
    rw [show score x + (h₀ + Hc x) ≤ s ↔ score x ≤ u - Hc x by
      constructor <;> intro h <;> simp only [u] at * <;> linarith]
    exact outer_col_iff x _
  have hAB : A ⊆ B ∪ E := by
    intro x hx
    by_cases hb : u < Hc x
    · exact Or.inr (Or.inl hb)
    by_cases hs : ∃ j, |outerStat u Hc x j - u| ≤ outerStrip u Hc x j
    · exact Or.inr (Or.inr hs)
    push_neg at hb hs
    left
    intro j
    have hup := (outer_col_sandwich x j u Hc hn hb).2 ((hA x).mp hx j)
    have := hs j
    rw [lt_abs] at this
    rcases this with h | h <;> linarith
  have hBA : B ⊆ A ∪ E := by
    intro x hx
    by_cases hb : u < Hc x
    · exact Or.inr (Or.inl hb)
    by_cases hs : ∃ j, |outerStat u Hc x j - u| ≤ outerStrip u Hc x j
    · exact Or.inr (Or.inr hs)
    push_neg at hb hs
    left
    rw [hA]
    intro j
    apply (outer_col_sandwich x j u Hc hn hb).1
    have h1 := hx j
    have := hs j
    rw [lt_abs] at this
    rcases this with h | h <;> linarith
  have hE : μ.real E ≤ μ.real {x | u < Hc x} +
      μ.real {x | ∃ j, |outerStat u Hc x j - u| ≤ outerStrip u Hc x j} :=
    measureReal_union_le _ _
  have h1 : μ.real A ≤ μ.real B + μ.real E :=
    (measureReal_mono hAB).trans (measureReal_union_le _ _)
  have h2 : μ.real B ≤ μ.real A + μ.real E :=
    (measureReal_mono hBA).trans (measureReal_union_le _ _)
  rw [abs_le]; constructor <;> linarith

/-- **Named input: the outer moved-row expansion** (moved-row analogue of Thm 2.5 under (M1)):
the lifted moved-row orthant at `u` has probability `G_A(u) + C(u)` up to `E`. -/
def OuterMovedExpansion (P : ProbabilityMeasure (Vec p)) (n : ℕ) (u : ℝ)
    (Hc : Rows n p → ℝ) (A : Matrix (Fin p) (Fin p) ℝ) (C : ℝ → ℝ) (E : ℝ) : Prop :=
  |(sample P n).real {x | ∀ j, outerStat u Hc x j ≤ u} - gaussianMaxCDF A u - C u| ≤ E

/-- **(W7) for the outer experiment.** -/
theorem outer_moved_of_expansion [NeZero p] (P : ProbabilityMeasure (Vec p)) (hn : 0 < n)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {s a K R L E : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm s K R) (hf : 0 < gt lam Bm s) (hGt : gaussianMaxCDF A s = a)
    (C : ℝ → ℝ) (Hc : Rows n p → ℝ)
    (hR : |C s / gt lam Bm s| ≤ R)
    (hexp : OuterMovedExpansion P n (s - C s / gt lam Bm s) Hc A C E)
    (hC : |C (s - C s / gt lam Bm s) - C s| ≤ L * |C s / gt lam Bm s|) :
    |(sample P n).real {x | score x + (C s / gt lam Bm s + Hc x) ≤ s} - a| ≤
      E + K * (C s / gt lam Bm s) ^ 2 + L * |C s / gt lam Bm s| +
        ((sample P n).real {x | s - C s / gt lam Bm s < Hc x} +
          (sample P n).real {x | ∃ j, |outerStat (s - C s / gt lam Bm s) Hc x j -
            (s - C s / gt lam Bm s)| ≤ outerStrip (s - C s / gt lam Bm s) Hc x j}) := by
  set h₀ := C s / gt lam Bm s
  have hred := outer_event_reduce P hn s h₀ Hc
  have hsb := moved_shift_back A Bm hl hcov hK hD hR C hexp hC
  have hcan : gaussianMaxCDF A s - h₀ * gt lam Bm s + C s = a := by
    rw [hGt]; simp only [h₀]; field_simp
  rw [hcan] at hsb
  calc _ = |((sample P n).real {x | score x + (h₀ + Hc x) ≤ s} -
          (sample P n).real {x | ∀ j, outerStat (s - h₀) Hc x j ≤ s - h₀}) +
        ((sample P n).real {x | ∀ j, outerStat (s - h₀) Hc x j ≤ s - h₀} - a)| := by
          congr 1; ring
    _ ≤ _ := by
      refine (abs_add _ _).trans ?_
      linarith

/-- **Removing a remainder from the outer shift.** -/
theorem rem_event_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X rem : Ω → ℝ) (s : ℝ) :
    |μ.real {ω | X ω + rem ω ≤ s} - μ.real {ω | X ω ≤ s}| ≤ μ.real {ω | |X ω - s| ≤ |rem ω|} := by
  set B := {ω | |X ω - s| ≤ |rem ω|}
  have h1 : {ω | X ω + rem ω ≤ s} ⊆ {ω | X ω ≤ s} ∪ B := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union, B] at hω ⊢
    by_cases h : X ω ≤ s
    · exact Or.inl h
    · right; push_neg at h
      rw [abs_of_pos (by linarith)]
      have := neg_abs_le (rem ω); linarith
  have h2 : {ω | X ω ≤ s} ⊆ {ω | X ω + rem ω ≤ s} ∪ B := by
    intro ω hω
    simp only [Set.mem_setOf_eq, Set.mem_union, B] at hω ⊢
    by_cases h : X ω + rem ω ≤ s
    · exact Or.inl h
    · right; push_neg at h
      rw [abs_of_nonpos (by linarith)]
      have := le_abs_self (rem ω); linarith
  have a1 := (measureReal_mono h1).trans (measureReal_union_le (μ := μ) _ _)
  have a2 := (measureReal_mono h2).trans (measureReal_union_le (μ := μ) _ _)
  rw [abs_le]; constructor <;> linarith

/-- The centred row-sum part of the outer shift. -/
def rowSumH (φ : Vec p → ℝ) (x : Rows n p) : ℝ := (∑ i, φ (x i)) / Real.sqrt n

/-- **(W7) for the outer experiment with a linearized shift.** The shift is
`H x = h₀ + rowSumH φ x + rem x` with `h₀ = C(s)/g(s)`; the expansion is needed only for the
row-sum part (sums of i.i.d. moved rows), and the remainder costs a crossing band. -/
theorem outer_moved_rowsum [NeZero p] (P : ProbabilityMeasure (Vec p)) (hn : 0 < n)
    (A Bm : Matrix (Fin p) (Fin p) ℝ) {lam : ℝ} (hl : 0 < lam)
    (hcov : ∀ r : Fin p → ℝ, ∑ l, (∑ j, r j * A j l) ^ 2 =
      ∑ l, (∑ j, r j * Bm j l) ^ 2 + lam * ∑ j, r j ^ 2) {s a K R L E : ℝ} (hK : 0 ≤ K)
    (hD : DensityLip lam Bm s K R) (hf : 0 < gt lam Bm s) (hGt : gaussianMaxCDF A s = a)
    (C : ℝ → ℝ) (φ : Vec p → ℝ) (rem : Rows n p → ℝ)
    (hR : |C s / gt lam Bm s| ≤ R)
    (hexp : OuterMovedExpansion P n (s - C s / gt lam Bm s) (rowSumH φ) A C E)
    (hC : |C (s - C s / gt lam Bm s) - C s| ≤ L * |C s / gt lam Bm s|) :
    |(sample P n).real {x | score x + (C s / gt lam Bm s + rowSumH φ x + rem x) ≤ s} - a| ≤
      E + K * (C s / gt lam Bm s) ^ 2 + L * |C s / gt lam Bm s| +
        ((sample P n).real {x | s - C s / gt lam Bm s < rowSumH φ x} +
          (sample P n).real {x | ∃ j, |outerStat (s - C s / gt lam Bm s) (rowSumH φ) x j -
            (s - C s / gt lam Bm s)| ≤ outerStrip (s - C s / gt lam Bm s) (rowSumH φ) x j}) +
        (sample P n).real {x | |score x + (C s / gt lam Bm s + rowSumH φ x) - s| ≤ |rem x|} := by
  have h1 := outer_moved_of_expansion P hn A Bm hl hcov hK hD hf hGt C (rowSumH φ) hR hexp hC
  have h2 := rem_event_le (sample P n : Measure (Rows n p))
    (fun x => score x + (C s / gt lam Bm s + rowSumH φ x)) rem s
  have e : {x : Rows n p | score x + (C s / gt lam Bm s + rowSumH φ x + rem x) ≤ s} =
      {x | score x + (C s / gt lam Bm s + rowSumH φ x) + rem x ≤ s} := by
    ext x; simp only [Set.mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [e]
  calc _ = |((sample P n).real {x | score x + (C s / gt lam Bm s + rowSumH φ x) + rem x ≤ s} -
          (sample P n).real {x | score x + (C s / gt lam Bm s + rowSumH φ x) ≤ s}) +
        ((sample P n).real {x | score x + (C s / gt lam Bm s + rowSumH φ x) ≤ s} - a)| := by
          congr 1; ring
    _ ≤ _ := (abs_add _ _).trans (by linarith)

end Section811
end OrdinaryWildThreeHalves
