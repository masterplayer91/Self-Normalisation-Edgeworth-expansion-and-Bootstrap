import SelfNormalized.Section815ShiftCol

open MeasureTheory ProbabilityTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

/-- **Cramér bound for the moved coordinate under a bounded row tilt**, on a bounded range of
frequencies, from (M1) for the original coordinate. -/
theorem moved_tilt_cramer {p n : ℕ} (P : ProbabilityMeasure (Vec p)) {Cstar bC ρ : ℝ}
    (hM1 : DoubleWild.ProjCramer P Cstar bC ρ n) (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * n)⌉₊)
    {g : Vec p → ℝ} (gm : Measurable g) {L : ℝ} (cap : ∀ y, |g y| ≤ L)
    (s : ℝ) (N : ℕ) {φ : Vec p → ℝ} (φm : Measurable φ)
    (φi : Integrable φ (P : Measure (Vec p))) (j : Fin p) {S r : ℝ} (hr : bC ≤ |r|)
    (hS : |r| ≤ S) :
    ‖chf (((rowTilt P g gm cap : ProbabilityMeasure (Vec p)) : Measure (Vec p)).map
        (movedZ s N φ j)) r‖ ≤
      ρ + S * (∫ y, |φ y| ∂(P : Measure (Vec p))) +
        2 * exp (2 * L) * ∫ y, |g y| ∂(P : Measure (Vec p)) := by
  have f₀m : Measurable fun y : Vec p => Section811.origRow s N y j := by
    unfold Section811.origRow; fun_prop
  have zm : Measurable (movedZ s N φ j) := by unfold movedZ; exact f₀m.add φm
  have e : (fun y => movedZ s N φ j y - Section811.origRow s N y j) = φ := by
    funext y; unfold movedZ; ring
  have hi : Integrable (fun y => movedZ s N φ j y - Section811.origRow s N y j)
      (P : Measure (Vec p)) := by rw [e]; exact φi
  have h := moved_chf_bound P gm cap zm f₀m hi r ρ (origRow_chf_le P hM1 hJ j s N r hr)
  have e2 : ∀ y, |movedZ s N φ j y - Section811.origRow s N y j| = |φ y| := by
    intro y; unfold movedZ; ring_nf
  simp only [e2] at h
  have hφ : 0 ≤ ∫ y, |φ y| ∂(P : Measure (Vec p)) := integral_nonneg fun _ => abs_nonneg _
  have : |r| * (∫ y, |φ y| ∂(P : Measure (Vec p))) ≤ S * ∫ y, |φ y| ∂(P : Measure (Vec p)) :=
    mul_le_mul_of_nonneg_right hS hφ
  linarith

/-- **Tilted moved price for the shifted crossing** (the hypothesis `hT` of
`shifted_col_cross`, for one sign `σ`), from (M1). -/
theorem moved_tilt_price {p n : ℕ} (P : ProbabilityMeasure (Vec p)) {Cstar bC ρ : ℝ}
    (hM1 : DoubleWild.ProjCramer P Cstar bC ρ n) (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * n)⌉₊)
    {g : Vec p → ℝ} (gm : Measurable g) {L : ℝ} (cap : ∀ y, |g y| ≤ L)
    (s : ℝ) {φ : Vec p → ℝ} (φm : Measurable φ)
    (φi : Integrable φ (P : Measure (Vec p))) (j : Fin p) {b S ρ' : ℝ} (hb : 0 < b) (hbC : bC ≤ b)
    (h2b : 2 * b ≤ S)
    (hρ' : ρ + S * (∫ y, |φ y| ∂(P : Measure (Vec p))) +
        2 * exp (2 * L) * ∫ y, |g y| ∂(P : Measure (Vec p)) ≤ ρ')
    (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (v₁ : Rows k p → ℝ) (v₂ : Rows l p → ℝ) (vm₁ : Measurable v₁) (vm₂ : Measurable v₂)
    (vn₁ : ∀ a, 0 ≤ v₁ a) (vn₂ : ∀ b, 0 ≤ v₂ b)
    (vi₁ : Integrable v₁ (sample (rowTilt P g gm cap) k))
    (vi₂ : Integrable v₂ (sample (rowTilt P g gm cap) l)) :
    (sample (rowTilt P g gm cap) (k + l)).real
        {x | |(∑ i, movedZ s (k + l) φ j (x i)) / sqrt ((k + l : ℕ) : ℝ) - s| ≤
          v₁ (WildTangentStrip.halves k l x).1 + v₂ (WildTangentStrip.halves k l x).2} ≤
      48 / 43 * (√(((k + l : ℕ) : ℝ) / l) * √(π / ((1 - ρ' ^ 2) / (8 * b ^ 2)))) *
          (2 * ∫ a, v₁ a ∂(sample (rowTilt P g gm cap) k)) +
        48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ' ^ 2) / (8 * b ^ 2))) + 2 * ρ' ^ l) +
        (48 / 43 * (√(((k + l : ℕ) : ℝ) / k) * √(π / ((1 - ρ' ^ 2) / (8 * b ^ 2)))) *
          (2 * ∫ c, v₂ c ∂(sample (rowTilt P g gm cap) l)) +
        48 / 43 * (1 / (S * √(k : ℝ)) * √(π / ((1 - ρ' ^ 2) / (8 * b ^ 2))) + 2 * ρ' ^ k)) := by
  have zm : Measurable (movedZ s (k + l) φ j) := by
    unfold movedZ Section811.origRow; exact (by fun_prop : Measurable _).add φm
  refine iid_moved_price (rowTilt P g gm cap) zm hb hρ0 hρ1 h2b ?_ k l hk hl v₁ v₂ vm₁ vm₂
    vn₁ vn₂ vi₁ vi₂ s
  intro r hr1 hr2
  exact (moved_tilt_cramer P hM1 hJ gm cap s (k + l) φm φi j (hbC.trans hr1) hr2).trans hρ'

/-- The half-sample moved price of `iid_moved_price` under an iid law `Q`. -/
noncomputable def movedPrice {p : ℕ} (Q : ProbabilityMeasure (Vec p)) (k l : ℕ) (ρ b S : ℝ)
    (v₁ : Rows k p → ℝ) (v₂ : Rows l p → ℝ) : ℝ :=
  48 / 43 * (√(((k + l : ℕ) : ℝ) / l) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) *
      (2 * ∫ a, v₁ a ∂(sample Q k)) +
    48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ l) +
    (48 / 43 * (√(((k + l : ℕ) : ℝ) / k) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) *
      (2 * ∫ c, v₂ c ∂(sample Q l)) +
    48 / 43 * (1 / (S * √(k : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ k))

/-- **Per-column shifted crossing, priced.** On `{|column_j + rowSumH φ − s| ≤ w₁ + w₂,
w₁ + w₂ + |rowSumH φ| ≤ 1/s}` (half widths `w₁, w₂`), the probability is at most
`e^{1−s²} Σ_σ Z_σ · movedPrice(tilt σ, stripHalf)` plus the large-entry debit. -/
theorem shifted_col_priced {k l p n : ℕ} [NeZero k] [NeZero l] [NeZero (k + l)] [NeZero p]
    (P : ProbabilityMeasure (Vec p)) {M κ K τm Cm L : ℝ} (data : dataClass P M κ K)
    (mills : ScalarIIDMills M τm Cm) (Cn : 0 ≤ Cm) (j : Fin p) {s h : ℝ} (s3 : 3 ≤ s) (hh : 0 < h)
    (n4 : 4 ≤ k + l) (range : 2 * ((1 + (s - 3 / s)) ^ 3 / sqrt ((k + l : ℕ) : ℝ)) ≤ τm)
    (lev : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y : ℝ,
      |(s / sqrt ((k + l : ℕ) : ℝ)) * cut h y + σ * (s ^ 2 / ((k + l : ℕ) : ℝ)) * (cut h y ^ 2 - 1)| ≤ L)
    {Cstar bC ρ : ℝ} (hM1 : DoubleWild.ProjCramer P Cstar bC ρ n)
    (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * n)⌉₊)
    (φ : Vec p → ℝ) (φm : Measurable φ) (φi : Integrable φ (P : Measure (Vec p)))
    {b S ρ' : ℝ} (hb : 0 < b) (hbC : bC ≤ b) (h2b : 2 * b ≤ S)
    (hρ' : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ρ + S * (∫ y, |φ y| ∂(P : Measure (Vec p))) +
        2 * exp (2 * L) * ∫ y, |rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j y|
          ∂(P : Measure (Vec p)) ≤ ρ')
    (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (w₁ : Rows k p → ℝ) (w₂ : Rows l p → ℝ) (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ c, 0 ≤ w₂ c)
    (vi₁ : ∀ σ (hσ : σ = 1 ∨ σ = -1), Integrable (stripHalf (k + l) s φ j w₁)
      (sample (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j)
          (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j))) k))
    (vi₂ : ∀ σ (hσ : σ = 1 ∨ σ = -1), Integrable (stripHalf (k + l) s φ j w₂)
      (sample (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j)
          (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j))) l)) :
    (sample P (k + l)).real {x | |column x j + Section811.rowSumH φ x - s| ≤
        w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 ∧
        w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 +
          |Section811.rowSumH φ x| ≤ 1 / s} ≤
      exp (1 - s ^ 2) * (
        (∫ x, exp (twoTilt (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) 1 h j x)
          ∂sample P (k + l)) *
          movedPrice (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) 1 h j)
            (rowG_measurable _ _ _ _ j) (fun y => lev 1 (Or.inl rfl) (y j))) k l ρ' b S
            (stripHalf (k + l) s φ j w₁) (stripHalf (k + l) s φ j w₂) +
        (∫ x, exp (twoTilt (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) (-1) h j x)
          ∂sample P (k + l)) *
          movedPrice (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) (-1) h j)
            (rowG_measurable _ _ _ _ j) (fun y => lev (-1) (Or.inr rfl) (y j))) k l ρ' b S
            (stripHalf (k + l) s φ j w₁) (stripHalf (k + l) s φ j w₂)) +
      ((k + l : ℕ) : ℝ) * (M / h ^ 4) * (Cm * exp (-((s - 3 / s) ^ 2) / 2) / (s - 3 / s)) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (NeZero.ne k)
  have hl : 0 < l := Nat.pos_of_ne_zero (NeZero.ne l)
  have hN : 0 < k + l := by omega
  have sp : 0 < s := by linarith
  have hWm : Measurable fun x : Rows (k + l) p =>
      w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 :=
    (wm₁.comp (measurable_pi_lambda (fun x : Rows (k + l) p => (WildTangentStrip.halves k l x).1)
        fun i => measurable_pi_apply _)).add
      (wm₂.comp (measurable_pi_lambda (fun x : Rows (k + l) p => (WildTangentStrip.halves k l x).2)
        fun i => measurable_pi_apply _))
  let T : ℝ → ℝ := fun σ => if hσ : σ = 1 ∨ σ = -1 then
    movedPrice (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j)
      (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j))) k l ρ' b S
      (stripHalf (k + l) s φ j w₁) (stripHalf (k + l) s φ j w₂) else 0
  have key := shifted_col_cross P data mills Cn j s3 hh n4 range lev φ φm _ hWm
    (stripHalf (k + l) s φ j w₁) (stripHalf (k + l) s φ j w₂)
    (fun x _ hg => strip_majorant s (by linarith) φ j w₁ w₂ wn₁ wn₂ hN x hg) T
    (fun σ hσ => by
      simp only [T, dif_pos hσ]
      exact moved_tilt_price P hM1 hJ (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j)) s φm φi
        j hb hbC h2b (hρ' σ hσ) hρ0 hρ1 k l hk hl _ _
        (stripHalf_measurable _ s φm j wm₁) (stripHalf_measurable _ s φm j wm₂)
        (stripHalf_nonneg _ sp φ j wn₁) (stripHalf_nonneg _ sp φ j wn₂) (vi₁ σ hσ) (vi₂ σ hσ))
  simpa [T] using key

theorem markov_gen {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (V : α → ℝ) (hV : ∀ w, 0 ≤ V w) (hi : Integrable V μ) {ω₀ : ℝ} (hω : 0 < ω₀) :
    μ.real {w | ω₀ < V w} ≤ (∫ w, V w ∂μ) / ω₀ := by
  have h := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hV) hi ω₀
  have hsub : μ.real {w | ω₀ < V w} ≤ μ.real {w | ω₀ ≤ V w} :=
    measureReal_mono (fun w (hw : ω₀ < V w) => show ω₀ ≤ V w from hw.le) (measure_ne_top _ _)
  rw [le_div_iff₀ hω]
  have : ω₀ * μ.real {w | ω₀ ≤ V w} ≤ ∫ w, V w ∂μ := h
  nlinarith

/-- **Outer crossing of the shifted max statistic.** `P(|max_j column_j + rowSumH φ − s| ≤ w₁ + w₂)`
is at most the Markov gate `s·E(w₁ + w₂ + |rowSumH φ|)` plus the per-column priced crossings. -/
theorem shifted_outer_cross {k l p n : ℕ} [NeZero k] [NeZero l] [NeZero (k + l)] [NeZero p]
    (P : ProbabilityMeasure (Vec p)) {M κ K τm Cm L : ℝ} (data : dataClass P M κ K)
    (mills : ScalarIIDMills M τm Cm) (Cn : 0 ≤ Cm) {s h : ℝ} (s3 : 3 ≤ s) (hh : 0 < h)
    (n4 : 4 ≤ k + l) (range : 2 * ((1 + (s - 3 / s)) ^ 3 / sqrt ((k + l : ℕ) : ℝ)) ≤ τm)
    (lev : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y : ℝ,
      |(s / sqrt ((k + l : ℕ) : ℝ)) * cut h y + σ * (s ^ 2 / ((k + l : ℕ) : ℝ)) * (cut h y ^ 2 - 1)| ≤ L)
    {Cstar bC ρ : ℝ} (hM1 : DoubleWild.ProjCramer P Cstar bC ρ n)
    (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * n)⌉₊)
    (φ : Vec p → ℝ) (φm : Measurable φ) (φi : Integrable φ (P : Measure (Vec p)))
    {b S ρ' : ℝ} (hb : 0 < b) (hbC : bC ≤ b) (h2b : 2 * b ≤ S)
    (hρ' : ∀ j σ, (σ = 1 ∨ σ = -1) → ρ + S * (∫ y, |φ y| ∂(P : Measure (Vec p))) +
        2 * exp (2 * L) * ∫ y, |rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j y|
          ∂(P : Measure (Vec p)) ≤ ρ')
    (hρ0 : 0 ≤ ρ') (hρ1 : ρ' < 1)
    (w₁ : Rows k p → ℝ) (w₂ : Rows l p → ℝ) (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ c, 0 ≤ w₂ c)
    (vi₁ : ∀ j σ (hσ : σ = 1 ∨ σ = -1), Integrable (stripHalf (k + l) s φ j w₁)
      (sample (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j)
          (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j))) k))
    (vi₂ : ∀ j σ (hσ : σ = 1 ∨ σ = -1), Integrable (stripHalf (k + l) s φ j w₂)
      (sample (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j)
          (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j))) l))
    (gi : Integrable (fun x : Rows (k + l) p => w₁ (WildTangentStrip.halves k l x).1 +
      w₂ (WildTangentStrip.halves k l x).2 + |Section811.rowSumH φ x|) (sample P (k + l))) :
    (sample P (k + l)).real {x | |score x + Section811.rowSumH φ x - s| ≤
        w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2} ≤
      s * (∫ x, (w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 +
        |Section811.rowSumH φ x|) ∂sample P (k + l)) +
      ∑ j, (exp (1 - s ^ 2) * (
        (∫ x, exp (twoTilt (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) 1 h j x)
          ∂sample P (k + l)) *
          movedPrice (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) 1 h j)
            (rowG_measurable _ _ _ _ j) (fun y => lev 1 (Or.inl rfl) (y j))) k l ρ' b S
            (stripHalf (k + l) s φ j w₁) (stripHalf (k + l) s φ j w₂) +
        (∫ x, exp (twoTilt (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) (-1) h j x)
          ∂sample P (k + l)) *
          movedPrice (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) (-1) h j)
            (rowG_measurable _ _ _ _ j) (fun y => lev (-1) (Or.inr rfl) (y j))) k l ρ' b S
            (stripHalf (k + l) s φ j w₁) (stripHalf (k + l) s φ j w₂)) +
      ((k + l : ℕ) : ℝ) * (M / h ^ 4) * (Cm * exp (-((s - 3 / s) ^ 2) / 2) / (s - 3 / s))) := by
  have sp : 0 < s := by linarith
  have hWm : Measurable fun x : Rows (k + l) p =>
      w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 :=
    (wm₁.comp (measurable_pi_lambda (fun x : Rows (k + l) p => (WildTangentStrip.halves k l x).1)
        fun i => measurable_pi_apply _)).add
      (wm₂.comp (measurable_pi_lambda (fun x : Rows (k + l) p => (WildTangentStrip.halves k l x).2)
        fun i => measurable_pi_apply _))
  have hRm : Measurable fun x : Rows (k + l) p => Section811.rowSumH φ x := by
    unfold Section811.rowSumH
    exact (Finset.measurable_sum _ fun i _ => φm.comp (measurable_pi_apply i)).div_const _
  have U := shifted_cross_union P s (fun x => Section811.rowSumH φ x) _ hRm hWm
  have gate := markov_gen (sample P (k + l) : Measure (Rows (k + l) p))
    (fun x => w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 +
      |Section811.rowSumH φ x|)
    (fun x => add_nonneg (add_nonneg (wn₁ _) (wn₂ _)) (abs_nonneg _)) gi (one_div_pos.mpr sp)
  rw [div_div_eq_mul_div, div_one, mul_comm] at gate
  refine U.trans (add_le_add gate (Finset.sum_le_sum fun j _ => ?_))
  exact shifted_col_priced P data mills Cn j s3 hh n4 range lev hM1 hJ φ φm φi hb hbC h2b
    (hρ' j) hρ0 hρ1 w₁ w₂ wm₁ wm₂ wn₁ wn₂ (vi₁ j) (vi₂ j)

end Section813
end OrdinaryWildThreeHalves
