/-
  Tilted strip means and the ordinary gate for a shifted crossing.
  On a gate failure we have 1 < 2sW + s²R².  In particular, the shift costs
  only its second moment, avoiding the loss from first-moment Markov on |R|.
-/
import SelfNormalized.Section816MeansWidths

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

variable {p k l N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {M κ K A B s F : ℝ}
variable {φ : Vec p → ℝ}

theorem HalfLaw.halfR_sq (h : HalfLaw P Q A B) (hf : RowMoment P φ 0 F)
    (hk : k ≤ N) :
    MeanLe (sample Q k) (fun a => halfR N φ a ^ 2) (N * (halfCost N A B * F)) := by
  have e : (fun a : Rows k p => halfR N φ a ^ 2) =
      fun a => (N : ℝ) * (((∑ i, φ (a i)) / N) ^ 2) := by
    funext a
    unfold halfR
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _), div_pow]
    by_cases hz : N = 0
    · simp [hz]
    have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hz
    field_simp
    ring
  rw [e]
  exact (h.sum_square hf hk).scale (Nat.cast_nonneg _)

def stripPrice (s D M F C : ℝ) (N : ℕ) : ℝ :=
  5 / 4 * C + (2 * s + 1 / s) * (D * M) + s / 2 * (N * (D * F))

/-- Under either law there are no remaining integrals of row functions in this price. -/
theorem HalfLaw.stripHalf_mean (h : HalfLaw P Q A B) (d : dataClass P M κ K)
    (hk : k ≤ N) (hs : 0 < s) (hf : RowMoment P φ 0 F) (j : Fin p)
    {w : Rows k p → ℝ} {C : ℝ} (hw : MeanLe (sample Q k) w C) :
    MeanLe (sample Q k) (stripHalf N s φ j w) (stripPrice s (halfCost N A B) M F C N) := by
  have z : MeanLe (sample Q k) (fun a => halfDelta N j a ^ 2)
      (halfCost N A B * M) := h.cSum_square (rowMoment_sq d j) hk
  exact ((hw.scale (by norm_num : (0:ℝ) ≤ 5 / 4)).add
    (z.scale (by positivity : 0 ≤ 2 * s + 1 / s))).add
      ((h.halfR_sq hf hk).scale (by positivity : 0 ≤ s / 2))

theorem rowSumH_square (hf : RowMoment P φ 0 F) (N : ℕ) :
    MeanLe (sample P N) (fun x => Section811.rowSumH φ x ^ 2) F := by
  have hF : 0 ≤ F := (integral_nonneg fun _ => sq_nonneg _).trans hf.sq.le
  apply ((HalfLaw.base P).halfR_sq hf (le_refl N)).enlarge
  by_cases hz : N = 0
  · simp [hz, hF]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast hz
  unfold halfCost
  rw [add_zero, ← mul_assoc, mul_one_div_cancel hN, one_mul]

def halvesWidth (w₁ : Rows k p → ℝ) (w₂ : Rows l p → ℝ) (x : Rows (k + l) p) : ℝ :=
  w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2

variable {w₁ : Rows k p → ℝ} {w₂ : Rows l p → ℝ} {c₁ c₂ : ℝ}

theorem halvesWidth_mean (h₁ : MeanLe (sample P k) w₁ c₁) (h₂ : MeanLe (sample P l) w₂ c₂) :
    MeanLe (sample P (k + l)) (halvesWidth w₁ w₂) (c₁ + c₂) := by
  have z := WildTangentStrip.iid_halves_preserving P k l
  have fst : MeasurePreserving Prod.fst ((sample P k).prod (sample P l)) (sample P k) :=
    ⟨measurable_fst, Measure.fst_prod⟩
  have snd : MeasurePreserving Prod.snd ((sample P k).prod (sample P l)) (sample P l) :=
    ⟨measurable_snd, Measure.snd_prod⟩
  exact (h₁.comp (fst.comp z)).add (h₂.comp (snd.comp z))

theorem half_gate_sq (hs : 0 < s) (hf : RowMoment P φ 0 F)
    (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ a, 0 ≤ w₂ a)
    (h₁ : MeanLe (sample P k) w₁ c₁) (h₂ : MeanLe (sample P l) w₂ c₂) :
    (sample P (k + l)).real {x | 1 / s < halvesWidth w₁ w₂ x + |Section811.rowSumH φ x|} ≤
      2 * s * (c₁ + c₂) + s ^ 2 * F := by
  let W := halvesWidth w₁ w₂
  let R := fun x : Rows (k + l) p => Section811.rowSumH φ x
  let G := fun x => 2 * s * W x + s ^ 2 * R x ^ 2
  have g : MeanLe (sample P (k + l)) G (2 * s * (c₁ + c₂) + s ^ 2 * F) :=
    ((halvesWidth_mean h₁ h₂).scale (by positivity : 0 ≤ 2 * s)).add
      ((rowSumH_square hf (k + l)).scale (sq_nonneg s))
  have g0 : ∀ x, 0 ≤ G x := fun x =>
    add_nonneg (mul_nonneg (by positivity) (add_nonneg (wn₁ _) (wn₂ _))) (by positivity)
  have z := markov_gen _ G g0 g.integrable zero_lt_one
  rw [div_one] at z
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (z.trans g.le)
  intro x hx
  change 1 / s < W x + |R x| at hx
  change 1 < 2 * s * W x + s ^ 2 * R x ^ 2
  rw [div_lt_iff₀ hs] at hx
  have hsq := sq_nonneg (s * |R x| - 1)
  rw [sub_sq, mul_pow, sq_abs] at hsq
  linarith

/-- Use the sharper gate directly with the same per-column event as `shifted_col_priced`. -/
theorem shifted_cross_union_sq [NeZero p] (hs : 0 < s) (hf : RowMoment P φ 0 F)
    (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ a, 0 ≤ w₂ a)
    (h₁ : MeanLe (sample P k) w₁ c₁) (h₂ : MeanLe (sample P l) w₂ c₂) :
    (sample P (k + l)).real {x | |score x + Section811.rowSumH φ x - s| ≤ halvesWidth w₁ w₂ x} ≤
      2 * s * (c₁ + c₂) + s ^ 2 * F +
        ∑ j, (sample P (k + l)).real {x | |column x j + Section811.rowSumH φ x - s| ≤
          halvesWidth w₁ w₂ x ∧ halvesWidth w₁ w₂ x + |Section811.rowSumH φ x| ≤ 1 / s} := by
  have wh := (WildTangentStrip.iid_halves_preserving P k l).measurable
  have wm : Measurable (halvesWidth w₁ w₂) :=
    (wm₁.comp wh.fst).add (wm₂.comp wh.snd)
  have rm : Measurable (fun x : Rows (k + l) p => Section811.rowSumH φ x) :=
    (Finset.measurable_sum _ fun i _ => hf.meas.comp (measurable_pi_apply i)).div_const _
  exact (shifted_cross_union P s _ _ rm wm).trans
    (add_le_add (half_gate_sq hs hf wn₁ wn₂ h₁ h₂) le_rfl)

end OrdinaryWildThreeHalves.Section813
