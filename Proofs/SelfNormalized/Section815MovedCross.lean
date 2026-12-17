/-
  Per-column crossing for normalized iid sums of a moved scalar, relative to `e^{-u²}`.

  * `tilt_change`: change of measure to the row-tilted law, for events on which `Σ g(xᵢ) ≥ c`.
  * `iid_half_cross`: half-sample crossing under any iid row law, with the width split between
    the two halves (each half's width is doubled and the other half supplies concentration).
  * `half_conc_of_range`: interval concentration of a half-sum from a range-limited Cramér bound,
    with a floor `u₀` (the least window the frequency range can resolve).
-/
import SelfNormalized.Section815RangeConc
import SelfNormalized.Section813SampleTilt
import SelfNormalized.Section813Witness

noncomputable section
open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

theorem exp_bdd_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {g : α → ℝ} (gm : Measurable g) {L : ℝ} (cap : ∀ x, |g x| ≤ L) :
    Integrable (fun x => exp (g x)) μ :=
  Integrable.mono' (integrable_const (exp L)) gm.exp.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))

theorem sample_exp_sum {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {g : α → ℝ}
    (gm : Measurable g) {L : ℝ} (cap : ∀ x, |g x| ≤ L) (N : ℕ) :
    ∫ x, exp (∑ i, g (x i)) ∂(sample P N) = (∫ y, exp (g y) ∂(P : Measure α)) ^ N := by
  have e : ∀ x : Fin N → α, exp (∑ i, g (x i)) = ∏ i, exp (g (x i)) := fun x => exp_sum _ _
  simp_rw [e]
  unfold sample
  let ms : ∀ _ : Fin N, MeasureSpace α := fun _ => ⟨(P : Measure α)⟩
  have := @integral_fintype_prod_eq_prod ℝ _ (Fin N) _ (fun _ => α)
    (fun _ y => exp (g y)) ms (fun _ => inferInstanceAs (SigmaFinite (P : Measure α)))
  calc _ = ∏ _i : Fin N, ∫ y, exp (g y) ∂(P : Measure α) := this
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Change of measure to the row-tilted law.** -/
theorem tilt_change {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {g : α → ℝ}
    (gm : Measurable g) {L : ℝ} (cap : ∀ x, |g x| ≤ L) (N : ℕ) (c : ℝ)
    (E : Set (Fin N → α)) (hE : MeasurableSet E) (hc : ∀ x ∈ E, c ≤ ∑ i, g (x i)) :
    (sample P N).real E ≤ (∫ y, exp (g y) ∂(P : Measure α)) ^ N * exp (-c) *
      (sample (rowTilt P g gm cap) N).real E := by
  set Z := ∫ y, exp (g y) ∂(P : Measure α)
  have hZ : 0 < Z := integral_exp_pos (exp_bdd_integrable _ gm cap)
  have hG : Measurable fun x : Fin N → α => ∑ i, g (x i) :=
    Finset.measurable_sum _ fun i _ => gm.comp (measurable_pi_apply i)
  have hGi : Integrable (fun x : Fin N → α => exp (∑ i, g (x i))) (sample P N) := by
    refine exp_bdd_integrable _ hG (L := N * L) fun x => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i, |g (x i)| ≤ ∑ _i : Fin N, L := Finset.sum_le_sum fun i _ => cap _
      _ = N * L := by simp
  have hint := sample_exp_sum P gm cap N
  rw [sample_rowTilt]
  rw [show ((sample P N).tilted fun x => ∑ i, g (x i)).real E =
      (((sample P N).tilted fun x => ∑ i, g (x i)) E).toReal from rfl,
    tilted_apply_eq_ofReal_integral' _ hE, hint,
    ENNReal.toReal_ofReal (setIntegral_nonneg hE fun x _ => by positivity)]
  have hZN : 0 < Z ^ N := pow_pos hZ N
  have hlow : exp c * (sample P N).real E ≤
      ∫ x in E, exp (∑ i, g (x i)) ∂(sample P N) := by
    rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrable_const _).integrableOn hGi.integrableOn hE
      fun x hx => exp_le_exp.mpr (hc x hx)
  rw [integral_div]
  rw [show Z ^ N * exp (-c) * ((∫ x in E, exp (∑ i, g (x i)) ∂(sample P N)) / Z ^ N) =
    exp (-c) * ∫ x in E, exp (∑ i, g (x i)) ∂(sample P N) by field_simp; ring]
  have h1 : exp (-c) * (exp c * (sample P N).real E) = (sample P N).real E := by
    rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
  rw [← h1]
  exact mul_le_mul_of_nonneg_left hlow (exp_pos _).le

/-- **Half-sample crossing for iid rows, width split between the halves.** -/
theorem iid_half_cross {α : Type*} [MeasurableSpace α] (Q : ProbabilityMeasure α) (k l : ℕ)
    (X₁ : (Fin k → α) → ℝ) (X₂ : (Fin l → α) → ℝ) (m₁ : Measurable X₁) (m₂ : Measurable X₂)
    (w₁ : (Fin k → α) → ℝ) (w₂ : (Fin l → α) → ℝ) (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ b, 0 ≤ w₂ b)
    (wi₁ : Integrable w₁ (sample Q k)) (wi₂ : Integrable w₂ (sample Q l))
    {K₁ K₂ ξ₁ ξ₂ : ℝ} (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hξ₁ : 0 ≤ ξ₁) (hξ₂ : 0 ≤ ξ₂)
    (c₂ : ∀ c δ, 0 ≤ δ → (sample Q l).real {b | |X₂ b - c| ≤ δ} ≤ K₂ * δ + ξ₂)
    (c₁ : ∀ c δ, 0 ≤ δ → (sample Q k).real {a | |X₁ a - c| ≤ δ} ≤ K₁ * δ + ξ₁) (u : ℝ) :
    (sample Q (k + l)).real {x | |X₁ (WildTangentStrip.halves k l x).1 +
        X₂ (WildTangentStrip.halves k l x).2 - u| ≤
        w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2} ≤
      K₂ * (2 * ∫ a, w₁ a ∂(sample Q k)) + ξ₂ + (K₁ * (2 * ∫ b, w₂ b ∂(sample Q l)) + ξ₁) := by
  set h := WildTangentStrip.halves (α := α) k l
  have hp := WildTangentStrip.iid_halves_preserving Q k l
  have hhm : Measurable h := hp.measurable
  set μ := (sample Q k).prod (sample Q l)
  set A := {q : (Fin k → α) × (Fin l → α) | |X₁ q.1 + X₂ q.2 - u| ≤ 2 * w₁ q.1}
  set B := {q : (Fin k → α) × (Fin l → α) | |X₁ q.1 + X₂ q.2 - u| ≤ 2 * w₂ q.2}
  have hA : MeasurableSet A := measurableSet_le
    (((m₁.comp measurable_fst).add (m₂.comp measurable_snd)).sub measurable_const).abs
    (measurable_const.mul (wm₁.comp measurable_fst))
  have hB : MeasurableSet B := measurableSet_le
    (((m₁.comp measurable_fst).add (m₂.comp measurable_snd)).sub measurable_const).abs
    (measurable_const.mul (wm₂.comp measurable_snd))
  have hsub : {x | |X₁ (h x).1 + X₂ (h x).2 - u| ≤ w₁ (h x).1 + w₂ (h x).2} ⊆ h ⁻¹' (A ∪ B) := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    simp only [Set.mem_preimage, Set.mem_union, A, B, Set.mem_setOf_eq]
    by_cases hw : w₂ (h x).2 ≤ w₁ (h x).1
    · left; linarith
    · right; push_neg at hw; linarith
  have step1 : (sample Q (k + l)).real {x | |X₁ (h x).1 + X₂ (h x).2 - u| ≤ w₁ (h x).1 + w₂ (h x).2}
      ≤ μ.real (A ∪ B) := by
    refine (measureReal_mono hsub (measure_ne_top _ _)).trans (le_of_eq ?_)
    rw [measureReal_def, measureReal_def, ← hp.map_eq, Measure.map_apply hhm (hA.union hB)]
  have hAB : μ.real (A ∪ B) ≤ μ.real A + μ.real B := measureReal_union_le _ _
  have bA : μ.real A ≤ K₂ * (2 * ∫ a, w₁ a ∂(sample Q k)) + ξ₂ := by
    have := Section811.half_crossing (sample Q k) (sample Q l) (fun a b => X₁ a + X₂ b)
      ((m₁.comp measurable_fst).add (m₂.comp measurable_snd)) (fun a => 2 * w₁ a)
      (measurable_const.mul wm₁) (fun a => by have := wn₁ a; positivity) (wi₁.const_mul 2) hK₂ hξ₂
      (s := u) (fun a δ hδ => by
        have := c₂ (u - X₁ a) δ hδ
        refine le_trans (le_of_eq ?_) this
        congr 1; ext b; simp only [Set.mem_setOf_eq]
        rw [show X₁ a + X₂ b - u = X₂ b - (u - X₁ a) by ring])
    rw [integral_const_mul] at this
    exact this
  have bB : μ.real B ≤ K₁ * (2 * ∫ b, w₂ b ∂(sample Q l)) + ξ₁ := by
    have hsw := (Measure.measurePreserving_swap (μ := sample Q k) (ν := sample Q l))
    have := Section811.half_crossing (sample Q l) (sample Q k) (fun b a => X₁ a + X₂ b)
      ((m₁.comp measurable_snd).add (m₂.comp measurable_fst)) (fun b => 2 * w₂ b)
      (measurable_const.mul wm₂) (fun b => by have := wn₂ b; positivity) (wi₂.const_mul 2) hK₁ hξ₁
      (s := u) (fun b δ hδ => by
        have := c₁ (u - X₂ b) δ hδ
        refine le_trans (le_of_eq ?_) this
        congr 1; ext a; simp only [Set.mem_setOf_eq]
        rw [show X₁ a + X₂ b - u = X₁ a - (u - X₂ b) by ring])
    rw [integral_const_mul] at this
    have hS' : MeasurableSet {q : (Fin l → α) × (Fin k → α) |
        |X₁ q.2 + X₂ q.1 - u| ≤ 2 * w₂ q.1} := measurableSet_le
      (((m₁.comp measurable_snd).add (m₂.comp measurable_fst)).sub measurable_const).abs
      (measurable_const.mul (wm₂.comp measurable_fst))
    refine le_trans (le_of_eq ?_) this
    show μ.real B = ((sample Q l).prod (sample Q k)).real
      {q : (Fin l → α) × (Fin k → α) | |X₁ q.2 + X₂ q.1 - u| ≤ 2 * w₂ q.1}
    rw [measureReal_def, measureReal_def, ← hsw.map_eq, Measure.map_apply measurable_swap hS']
    rfl
  linarith

/-- **Interval concentration of a half-sum from a range-limited Cramér bound.** -/
theorem half_conc_of_range {α : Type*} [MeasurableSpace α] (Q : ProbabilityMeasure α)
    {z : α → ℝ} (zm : Measurable z) {b ρ S : ℝ} (hb : 0 < b) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h2b : 2 * b ≤ S)
    (hcr : ∀ s, b ≤ |s| → |s| ≤ S → ‖chf ((Q : Measure α).map z) s‖ ≤ ρ)
    {l N : ℕ} (hl : 0 < l) (hN : 0 < N) (c δ : ℝ) (hδ : 0 ≤ δ) :
    (sample Q l).real {y | |(∑ i, z (y i)) / √(N : ℝ) - c| ≤ δ} ≤
      48 / 43 * (√((N : ℝ) / l) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) * δ +
        48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ l) := by
  set μz := (Q : Measure α).map z
  haveI : IsProbabilityMeasure μz := isProbabilityMeasure_map zm.aemeasurable
  have hl' : (0 : ℝ) < l := Nat.cast_pos.mpr hl
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsl : 0 < √(l : ℝ) := Real.sqrt_pos.mpr hl'
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN'
  have hS : 0 < S := by linarith
  set c' := (1 - ρ ^ 2) / (8 * b ^ 2)
  have hc' : 0 < c' := by
    have : ρ ^ 2 < 1 := by nlinarith
    have : 0 < 1 - ρ ^ 2 := by linarith
    positivity
  set u₀ := 1 / (S * √(l : ℝ))
  have hu₀ : 0 < u₀ := by positivity
  set v := max (δ * (√(N : ℝ) / √(l : ℝ))) u₀
  have hv : 0 < v := lt_of_lt_of_le hu₀ (le_max_right _ _)
  have hsmall : ∀ s, |s| ≤ b → ‖chf μz s‖ ≤ 1 - c' * s ^ 2 := fun s hs =>
    small_from_cramer_range μz hb hρ0 hρ (fun s h1 h2 => hcr s h1 (h2.trans h2b)) hs
  have hlarge : ∀ s, b ≤ |s| → |s| ≤ 1 / (v * √(l : ℝ)) → ‖chf μz s‖ ≤ ρ := by
    intro s h1 h2
    refine hcr s h1 (h2.trans ?_)
    have : 1 / (v * √(l : ℝ)) ≤ 1 / (u₀ * √(l : ℝ)) :=
      one_div_le_one_div_of_le (by positivity)
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hsl.le)
    refine this.trans (le_of_eq ?_)
    have e : u₀ * √(l : ℝ) = 1 / S := by
      simp only [u₀]; rw [div_mul_eq_mul_div, one_mul, mul_comm S, ← div_div, div_self hsl.ne']
    rw [e, one_div_one_div]
  have key := sum_concentration_range μz hl hc' hρ0 hsmall hv hlarge (c * (√(N : ℝ) / √(l : ℝ)))
  have hmap := pi_map_coord (Q : Measure α) zm l
  have hSm : Measurable fun y : Fin l → ℝ => (∑ i, y i) / √(l : ℝ) :=
    (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).div_const _
  have hset : MeasurableSet {y : Fin l → ℝ |
      |(∑ i, y i) / √(l : ℝ) - c * (√(N : ℝ) / √(l : ℝ))| ≤ v} :=
    measurableSet_le ((hSm.sub_const _).abs) measurable_const
  have hF : Measurable (fun x : Fin l → α => fun i => z (x i)) :=
    measurable_pi_lambda _ fun i => zm.comp (measurable_pi_apply i)
  rw [← hmap, map_measureReal_apply hF hset] at key
  have hsub : {y : Fin l → α | |(∑ i, z (y i)) / √(N : ℝ) - c| ≤ δ} ⊆
      (fun x : Fin l → α => fun i => z (x i)) ⁻¹'
        {y : Fin l → ℝ | |(∑ i, y i) / √(l : ℝ) - c * (√(N : ℝ) / √(l : ℝ))| ≤ v} := by
    intro y hy
    simp only [Set.mem_setOf_eq, Set.mem_preimage] at hy ⊢
    have e : (∑ i, z (y i)) / √(l : ℝ) - c * (√(N : ℝ) / √(l : ℝ)) =
        ((∑ i, z (y i)) / √(N : ℝ) - c) * (√(N : ℝ) / √(l : ℝ)) := by
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0:ℝ) < √(N : ℝ) / √(l : ℝ))]
    exact (mul_le_mul_of_nonneg_right hy (by positivity)).trans (le_max_left _ _)
  have step := (measureReal_mono hsub (measure_ne_top _ _)).trans key
  unfold sample
  refine step.trans ?_
  have hvle : v ≤ δ * (√(N : ℝ) / √(l : ℝ)) + u₀ :=
    max_le (le_add_of_nonneg_right hu₀.le) (le_add_of_nonneg_left (by positivity))
  have hq : 0 ≤ √(π / c') := Real.sqrt_nonneg _
  have e2 : √((N : ℝ) / l) = √(N : ℝ) / √(l : ℝ) := Real.sqrt_div' _ hl'.le
  rw [e2]
  have := mul_le_mul_of_nonneg_right hvle hq
  nlinarith

/-- **Characteristic function of a moved scalar under a bounded row tilt**, from a bound for a
reference scalar `f₀` under the untilted law. -/
theorem moved_chf_bound {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    {g z f₀ : α → ℝ} (gm : Measurable g) {L : ℝ} (cap : ∀ x, |g x| ≤ L) (zm : Measurable z)
    (f₀m : Measurable f₀) (hi : Integrable (fun y => z y - f₀ y) (P : Measure α)) (s ρ : ℝ)
    (h₀ : ‖chf ((P : Measure α).map f₀) s‖ ≤ ρ) :
    ‖chf (((rowTilt P g gm cap : ProbabilityMeasure α) : Measure α).map z) s‖ ≤
      ρ + |s| * (∫ y, |z y - f₀ y| ∂(P : Measure α)) +
        2 * exp (2 * L) * ∫ x, |g x| ∂(P : Measure α) := by
  have hc : Continuous fun y : ℝ => Complex.exp (↑(s * y) * Complex.I) := by fun_prop
  have e1 : chf (((rowTilt P g gm cap : ProbabilityMeasure α) : Measure α).map z) s =
      ∫ x, Complex.exp (↑(s * z x) * Complex.I) ∂(P : Measure α).tilted g := by
    unfold chf; rw [integral_map zm.aemeasurable hc.aestronglyMeasurable]; rfl
  have e2 : chf ((P : Measure α).map z) s =
      ∫ x, Complex.exp (↑(s * z x) * Complex.I) ∂(P : Measure α) := by
    unfold chf; rw [integral_map zm.aemeasurable hc.aestronglyMeasurable]
  have t1 := chf_tilted_close (P : Measure α) gm cap zm s
  have t2 := chf_map_perturb (P : Measure α) zm f₀m hi s
  rw [← e1, ← e2] at t1
  calc ‖chf (((rowTilt P g gm cap : ProbabilityMeasure α) : Measure α).map z) s‖
      ≤ ‖chf (((rowTilt P g gm cap : ProbabilityMeasure α) : Measure α).map z) s -
          chf ((P : Measure α).map z) s‖ +
        (‖chf ((P : Measure α).map z) s - chf ((P : Measure α).map f₀) s‖ +
          ‖chf ((P : Measure α).map f₀) s‖) := by
        refine (norm_le_insert' _ (chf ((P : Measure α).map z) s)).trans ?_
        rw [add_comm]
        refine add_le_add_left ?_ _
        exact (norm_le_insert' _ (chf ((P : Measure α).map f₀) s)).trans (by rw [add_comm])
    _ ≤ _ := by linarith

theorem cap_max {α : Type*} {z : α → ℝ} {θ Zm H : ℝ} (hθ : 0 < θ) (hz : ∀ y, z y ≤ Zm)
    (hH : 0 ≤ H) : ∀ y, |(fun y => θ * max (z y) (-H)) y| ≤ θ * max Zm H := by
  intro y
  simp only
  rw [abs_le]; constructor
  · have := le_max_right (z y) (-H)
    have h2 := le_max_right Zm H
    nlinarith
  · have h1 : max (z y) (-H) ≤ max Zm H :=
      max_le ((hz y).trans (le_max_left _ _)) (by linarith [le_max_right Zm H])
    exact mul_le_mul_of_nonneg_left h1 hθ.le

/-- **Per-column crossing of a moved iid sum.** On `{|S − u| ≤ w₁ + w₂ ≤ ω}`, with
`S = Σ z(xᵢ)/√N` and the row tilt `g = θ·max(z, −H)` (`θ = u'/√N`-type), the probability is at most
`Z_g^N e^{−θ√N(u−ω)}` times the tilted half-sample crossing price. -/
theorem moved_col_cross {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α)
    {z : α → ℝ} (zm : Measurable z) {θ Zm H : ℝ} (hθ : 0 < θ) (hz : ∀ y, z y ≤ Zm)
    (hH : 0 ≤ H) (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    {b ρ S : ℝ} (hb : 0 < b) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (h2b : 2 * b ≤ S)
    (hcr : ∀ s, b ≤ |s| → |s| ≤ S →
      ‖chf (((rowTilt P (fun y => θ * max (z y) (-H))
          ((measurable_const.mul (zm.max measurable_const)))
          (L := θ * max Zm H) (cap_max hθ hz hH) : ProbabilityMeasure α) : Measure α).map z)
          s‖ ≤ ρ)
    (w₁ : (Fin k → α) → ℝ) (w₂ : (Fin l → α) → ℝ) (wm₁ : Measurable w₁) (wm₂ : Measurable w₂)
    (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ b, 0 ≤ w₂ b)
    (wi₁ : Integrable w₁ (sample (rowTilt P (fun y => θ * max (z y) (-H))
          ((measurable_const.mul (zm.max measurable_const)))
          (L := θ * max Zm H) (cap_max hθ hz hH)) k))
    (wi₂ : Integrable w₂ (sample (rowTilt P (fun y => θ * max (z y) (-H))
          ((measurable_const.mul (zm.max measurable_const)))
          (L := θ * max Zm H) (cap_max hθ hz hH)) l))
    (u ω : ℝ) :
    (sample P (k + l)).real {x | |(∑ i, z (x i)) / √((k + l : ℕ) : ℝ) - u| ≤
        w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 ∧
        w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 ≤ ω} ≤
      (∫ y, exp (θ * max (z y) (-H)) ∂(P : Measure α)) ^ (k + l) *
        exp (-(θ * √((k + l : ℕ) : ℝ) * (u - ω))) *
      (48 / 43 * (√(((k + l : ℕ) : ℝ) / l) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) *
          (2 * ∫ a, w₁ a ∂(sample (rowTilt P (fun y => θ * max (z y) (-H))
            ((measurable_const.mul (zm.max measurable_const))) (L := θ * max Zm H) (cap_max hθ hz hH)) k)) +
        48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ l) +
        (48 / 43 * (√(((k + l : ℕ) : ℝ) / k) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) *
          (2 * ∫ b, w₂ b ∂(sample (rowTilt P (fun y => θ * max (z y) (-H))
            ((measurable_const.mul (zm.max measurable_const))) (L := θ * max Zm H) (cap_max hθ hz hH)) l)) +
        48 / 43 * (1 / (S * √(k : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ k))) := by
  set g : α → ℝ := fun y => θ * max (z y) (-H)
  have gm : Measurable g := measurable_const.mul (zm.max measurable_const)
  set Q := rowTilt P g gm (L := θ * max Zm H) (cap_max hθ hz hH)
  set N := k + l
  have hN : 0 < N := by omega
  have hN' : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN'
  set h := WildTangentStrip.halves (α := α) k l
  have hhm : Measurable h := (WildTangentStrip.iid_halves_preserving P k l).measurable
  have hSm : Measurable fun x : Fin N → α => (∑ i, z (x i)) / √(N : ℝ) :=
    (Finset.measurable_sum _ fun i _ => zm.comp (measurable_pi_apply i)).div_const _
  have hWm : Measurable fun x : Fin N → α => w₁ (h x).1 + w₂ (h x).2 :=
    (wm₁.comp (measurable_fst.comp hhm)).add (wm₂.comp (measurable_snd.comp hhm))
  set E := {x : Fin N → α | |(∑ i, z (x i)) / √(N : ℝ) - u| ≤ w₁ (h x).1 + w₂ (h x).2 ∧
      w₁ (h x).1 + w₂ (h x).2 ≤ ω}
  have hE : MeasurableSet E :=
    (measurableSet_le ((hSm.sub_const u).abs) hWm).inter (measurableSet_le hWm measurable_const)
  have hcE : ∀ x ∈ E, θ * √(N : ℝ) * (u - ω) ≤ ∑ i, g (x i) := by
    intro x hx
    obtain ⟨h1, h2⟩ := hx
    have hS : u - ω ≤ (∑ i, z (x i)) / √(N : ℝ) := by
      have := (abs_le.1 h1).1; linarith
    have hS' : √(N : ℝ) * (u - ω) ≤ ∑ i, z (x i) := by
      rw [le_div_iff₀ hsN] at hS; linarith
    calc θ * √(N : ℝ) * (u - ω) = θ * (√(N : ℝ) * (u - ω)) := by ring
      _ ≤ θ * ∑ i, z (x i) := mul_le_mul_of_nonneg_left hS' hθ.le
      _ = ∑ i, θ * z (x i) := by rw [Finset.mul_sum]
      _ ≤ ∑ i, g (x i) := Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (le_max_left _ _) hθ.le
  have step1 := tilt_change P gm (L := θ * max Zm H) (cap_max hθ hz hH) N _ E hE hcE
  -- crossing under the tilted law
  have hEsub : E ⊆ {x | |(∑ i : Fin k, z ((h x).1 i)) / √(N : ℝ) +
      (∑ i : Fin l, z ((h x).2 i)) / √(N : ℝ) - u| ≤ w₁ (h x).1 + w₂ (h x).2} := by
    intro x hx
    simp only [Set.mem_setOf_eq]
    have e : (∑ i, z (x i)) / √(N : ℝ) = (∑ i : Fin k, z ((h x).1 i)) / √(N : ℝ) +
        (∑ i : Fin l, z ((h x).2 i)) / √(N : ℝ) := by
      rw [← add_div]; congr 1
      simp only [h, WildTangentStrip.halves]
      exact Fin.sum_univ_add (fun i => z (x i))
    rw [← e]; exact hx.1
  have m₁ : Measurable fun a : Fin k → α => (∑ i, z (a i)) / √(N : ℝ) :=
    (Finset.measurable_sum _ fun i _ => zm.comp (measurable_pi_apply i)).div_const _
  have m₂ : Measurable fun b : Fin l → α => (∑ i, z (b i)) / √(N : ℝ) :=
    (Finset.measurable_sum _ fun i _ => zm.comp (measurable_pi_apply i)).div_const _
  have hcr' : ∀ s, b ≤ |s| → |s| ≤ S → ‖chf ((Q : Measure α).map z) s‖ ≤ ρ := hcr
  have hc2 := fun c δ hδ => half_conc_of_range Q zm hb hρ0 hρ h2b hcr' hl hN c δ hδ
  have hc1 := fun c δ hδ => half_conc_of_range Q zm hb hρ0 hρ h2b hcr' hk hN c δ hδ
  have hS : 0 < S := by linarith
  have hξ : ∀ j : ℕ, 0 ≤ 48 / 43 * (1 / (S * √(j : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) +
      2 * ρ ^ j) := fun j => mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hS.le (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)) (mul_nonneg zero_le_two (pow_nonneg hρ0 _)))
  have hcross := iid_half_cross Q k l _ _ m₁ m₂ w₁ w₂ wm₁ wm₂ wn₁ wn₂ wi₁ wi₂
    (by positivity) (by positivity) (hξ k) (hξ l) hc2 hc1 u
  have step2 := (measureReal_mono (μ := (sample Q N : Measure (Fin N → α))) hEsub
    (measure_ne_top _ _)).trans hcross
  have hZ : 0 ≤ (∫ y, exp (g y) ∂(P : Measure α)) ^ N * exp (-(θ * √(N : ℝ) * (u - ω))) := by
    have : 0 ≤ ∫ y, exp (g y) ∂(P : Measure α) := integral_nonneg fun _ => (exp_pos _).le
    positivity
  exact step1.trans (mul_le_mul_of_nonneg_left step2 hZ)

/-- **Moved crossing price under an iid row law with range-limited Cramér.** -/
theorem iid_moved_price {α : Type*} [MeasurableSpace α] (Q : ProbabilityMeasure α)
    {z : α → ℝ} (zm : Measurable z) {b ρ S : ℝ} (hb : 0 < b) (hρ0 : 0 ≤ ρ) (hρ : ρ < 1)
    (h2b : 2 * b ≤ S)
    (hcr : ∀ s, b ≤ |s| → |s| ≤ S → ‖chf ((Q : Measure α).map z) s‖ ≤ ρ)
    (k l : ℕ) (hk : 0 < k) (hl : 0 < l)
    (v₁ : (Fin k → α) → ℝ) (v₂ : (Fin l → α) → ℝ) (vm₁ : Measurable v₁) (vm₂ : Measurable v₂)
    (vn₁ : ∀ a, 0 ≤ v₁ a) (vn₂ : ∀ b, 0 ≤ v₂ b)
    (vi₁ : Integrable v₁ (sample Q k)) (vi₂ : Integrable v₂ (sample Q l)) (u : ℝ) :
    (sample Q (k + l)).real {x | |(∑ i, z (x i)) / √((k + l : ℕ) : ℝ) - u| ≤
        v₁ (WildTangentStrip.halves k l x).1 + v₂ (WildTangentStrip.halves k l x).2} ≤
      48 / 43 * (√(((k + l : ℕ) : ℝ) / l) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) *
          (2 * ∫ a, v₁ a ∂(sample Q k)) +
        48 / 43 * (1 / (S * √(l : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ l) +
        (48 / 43 * (√(((k + l : ℕ) : ℝ) / k) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2)))) *
          (2 * ∫ b, v₂ b ∂(sample Q l)) +
        48 / 43 * (1 / (S * √(k : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) + 2 * ρ ^ k)) := by
  have hN : 0 < k + l := by omega
  set h := WildTangentStrip.halves (α := α) k l
  have hEsub : {x : Fin (k + l) → α | |(∑ i, z (x i)) / √((k + l : ℕ) : ℝ) - u| ≤
      v₁ (h x).1 + v₂ (h x).2} ⊆ {x | |(∑ i : Fin k, z ((h x).1 i)) / √((k + l : ℕ) : ℝ) +
      (∑ i : Fin l, z ((h x).2 i)) / √((k + l : ℕ) : ℝ) - u| ≤ v₁ (h x).1 + v₂ (h x).2} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    have e : (∑ i, z (x i)) / √((k + l : ℕ) : ℝ) = (∑ i : Fin k, z ((h x).1 i)) / √((k + l : ℕ) : ℝ) +
        (∑ i : Fin l, z ((h x).2 i)) / √((k + l : ℕ) : ℝ) := by
      rw [← add_div]; congr 1
      simp only [h, WildTangentStrip.halves]
      exact Fin.sum_univ_add (fun i => z (x i))
    rw [← e]; exact hx
  have m₁ : Measurable fun a : Fin k → α => (∑ i, z (a i)) / √((k + l : ℕ) : ℝ) :=
    (Finset.measurable_sum _ fun i _ => zm.comp (measurable_pi_apply i)).div_const _
  have m₂ : Measurable fun b : Fin l → α => (∑ i, z (b i)) / √((k + l : ℕ) : ℝ) :=
    (Finset.measurable_sum _ fun i _ => zm.comp (measurable_pi_apply i)).div_const _
  have hS : 0 < S := by linarith
  have hξ : ∀ j : ℕ, 0 ≤ 48 / 43 * (1 / (S * √(j : ℝ)) * √(π / ((1 - ρ ^ 2) / (8 * b ^ 2))) +
      2 * ρ ^ j) := fun j => mul_nonneg (by norm_num) (add_nonneg
        (mul_nonneg (div_nonneg zero_le_one (mul_nonneg hS.le (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)) (mul_nonneg zero_le_two (pow_nonneg hρ0 _)))
  have hc2 := fun c δ hδ => half_conc_of_range Q zm hb hρ0 hρ h2b hcr hl hN c δ hδ
  have hc1 := fun c δ hδ => half_conc_of_range Q zm hb hρ0 hρ h2b hcr hk hN c δ hδ
  have hcross := iid_half_cross Q k l _ _ m₁ m₂ v₁ v₂ vm₁ vm₂ vn₁ vn₂ vi₁ vi₂
    (by positivity) (by positivity) (hξ k) (hξ l) hc2 hc1 u
  exact (measureReal_mono hEsub (measure_ne_top _ _)).trans hcross

end Section813
end OrdinaryWildThreeHalves
