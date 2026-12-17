/-
  Per-column crossing of the shifted outer statistic `column_j + Hc`, `Hc = rowSumH φ`.

  * `strip_two_tilt_sub`: the two-tilt strip likelihood ratio (Section813StripRatio) for any event
    inside the strip `{|column − s| ≤ W' ≤ 1/s}`, priced by that event under the tilted laws.
  * `shifted_col_cross`: on `{|column_j + Hc − s| ≤ W, W + |Hc| ≤ 1/s}`, change measure with the
    two diagonal tilts, lift the column to the moved sum `Σ (origRow_s + φ)/√N` (the strip enters the
    width), and price it by the half-sample crossing under the tilted iid law with range-limited
    concentration; rows with a large entry are charged by `high_observation_debit`.
-/
import SelfNormalized.Section815MovedCross
import SelfNormalized.Section815OuterColReduce
import SelfNormalized.Section813TwoHalf

noncomputable section
open MeasureTheory Real ProbabilityTheory

namespace OrdinaryWildThreeHalves
namespace Section813

/-- **Strip likelihood ratio for a sub-event of the strip.** -/
theorem strip_two_tilt_sub {n p : ℕ} [NeZero n] (P : ProbabilityMeasure (Vec p)) (j : Fin p)
    {s h L : ℝ} (s2 : 2 ≤ s) (hp : 0 < h)
    (lev : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y : ℝ,
      |(s / sqrt n) * cut h y + σ * (s ^ 2 / n) * (cut h y ^ 2 - 1)| ≤ L)
    (W : Rows n p → ℝ) (E : Set (Rows n p)) (Em : MeasurableSet E)
    (hEB : ∀ x ∈ E, |column x j - s| ≤ W x ∧ W x ≤ 1 / s) :
    let G : Set (Rows n p) := {x | ∀ i, |x i j| ≤ h}
    let F := fun σ : ℝ => twoTilt (n := n) (s / sqrt n) (s ^ 2 / n) σ h j
    (sample P n).real (E ∩ G) ≤ exp (1 - s ^ 2) * (
      (∫ x, exp (F 1 x) ∂sample P n) * ((sample P n).tilted (F 1)).real E +
      (∫ x, exp (F (-1) x) ∂sample P n) * ((sample P n).tilted (F (-1))).real E) := by
  intro G F
  have gmeas : MeasurableSet G := by
    rw [show G = ⋂ i : Fin n, {x : Rows n p | |x i j| ≤ h} by ext x; simp [G]]
    exact MeasurableSet.iInter fun i => measurableSet_le
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).abs) measurable_const
  have one (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : (sample P n).real (E ∩ G ∩ {x | s ^ 2 - 1 ≤ F σ x}) ≤
      exp (1 - s ^ 2) * ((∫ x, exp (F σ x) ∂sample P n) * ((sample P n).tilted (F σ)).real E) := by
    have Fm : Measurable (F σ) := twoTilt_measurable _ _ _ _ _
    have em : MeasurableSet (E ∩ G ∩ {x | s ^ 2 - 1 ≤ F σ x}) :=
      (Em.inter gmeas).inter (measurableSet_le measurable_const Fm)
    have gi : Integrable (fun x => exp (F σ x)) (sample P n) :=
      int_bdd _ Fm.exp (V := exp (∑ _ : Fin n, L)) (fun x => by
        rw [abs_of_pos (exp_pos _)]; apply exp_le_exp.mpr
        exact (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun i _ => lev σ hσ _)))
    have pr := tilted_event_pricing (sample P n) (F σ) (s ^ 2 - 1) _ em gi (fun x hx => hx.2)
    have zn : 0 ≤ ∫ x, exp (F σ x) ∂sample P n := integral_nonneg fun _ => (exp_pos _).le
    have mono : ((sample P n).tilted (F σ)).real (E ∩ G ∩ {x | s ^ 2 - 1 ≤ F σ x}) ≤
        ((sample P n).tilted (F σ)).real E :=
      measureReal_mono (fun x hx => hx.1.1) (measure_ne_top _ _)
    refine pr.trans ?_
    rw [show exp (1 - s ^ 2) = exp (-(s ^ 2 - 1)) by ring_nf]
    have := mul_le_mul_of_nonneg_left mono (mul_nonneg zn (exp_pos (-(s ^ 2 - 1))).le)
    linarith
  have cover : E ∩ G ⊆ (E ∩ G ∩ {x | s ^ 2 - 1 ≤ F 1 x}) ∪ (E ∩ G ∩ {x | s ^ 2 - 1 ≤ F (-1) x}) := by
    rintro x ⟨hx, good⟩
    obtain ⟨cl, wc⟩ := hEB x hx
    rcases twoTilt_lower x j s2 cl wc good with h1 | h1
    · exact Or.inl ⟨⟨hx, good⟩, h1⟩
    · exact Or.inr ⟨⟨hx, good⟩, h1⟩
  refine (measureReal_mono cover (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  have := add_le_add (one 1 (Or.inl rfl)) (one (-1) (Or.inr rfl))
  linarith

/-- The moved scalar of column `j` at threshold `s` with common row term `φ`. -/
def movedZ {p : ℕ} (s : ℝ) (N : ℕ) (φ : Vec p → ℝ) (j : Fin p) (y : Vec p) : ℝ :=
  Section811.origRow s N y j + φ y

theorem outerStat_rowSum {N p : ℕ} (s : ℝ) (φ : Vec p → ℝ) (x : Rows N p) (j : Fin p) :
    Section811.outerStat s (fun _ => Section811.rowSumH φ x) x j =
      (∑ i, movedZ s N φ j (x i)) / sqrt N := by
  unfold Section811.outerStat Section811.rowSumH movedZ
  rw [Finset.sum_add_distrib, add_div]

/-- **Per-column crossing of the shifted outer statistic** (core form: the tilted moved crossing
prices `T σ` are inputs). -/
theorem shifted_col_cross {k l p : ℕ} [NeZero k] [NeZero l] [NeZero (k + l)] [NeZero p]
    (P : ProbabilityMeasure (Vec p)) {M κ K τm Cm L : ℝ} (data : dataClass P M κ K)
    (mills : ScalarIIDMills M τm Cm) (Cn : 0 ≤ Cm) (j : Fin p) {s h : ℝ} (s3 : 3 ≤ s) (hh : 0 < h)
    (n4 : 4 ≤ k + l) (range : 2 * ((1 + (s - 3 / s)) ^ 3 / sqrt ((k + l : ℕ) : ℝ)) ≤ τm)
    (lev : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) → ∀ y : ℝ,
      |(s / sqrt ((k + l : ℕ) : ℝ)) * cut h y + σ * (s ^ 2 / ((k + l : ℕ) : ℝ)) * (cut h y ^ 2 - 1)| ≤ L)
    (φ : Vec p → ℝ) (φm : Measurable φ) (Wd : Rows (k + l) p → ℝ) (Wm : Measurable Wd)
    (v₁ : Rows k p → ℝ) (v₂ : Rows l p → ℝ)
    (hv : ∀ x : Rows (k + l) p, |column x j + Section811.rowSumH φ x - s| ≤ Wd x →
      Wd x + |Section811.rowSumH φ x| ≤ 1 / s →
      Wd x * (1 + |Section811.origδ x j| / 2) +
        |s - Section811.rowSumH φ x| * Section811.origδ x j ^ 2 / 2 +
        |Section811.rowSumH φ x * Section811.origδ x j| / 2 ≤
      v₁ (WildTangentStrip.halves k l x).1 + v₂ (WildTangentStrip.halves k l x).2)
    (T : ℝ → ℝ)
    (hT : ∀ σ (hσ : σ = 1 ∨ σ = -1),
      (sample (rowTilt P (rowG (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) σ h j)
          (rowG_measurable _ _ _ _ j) (fun y => lev σ hσ (y j))) (k + l)).real
        {x | |(∑ i, movedZ s (k + l) φ j (x i)) / sqrt ((k + l : ℕ) : ℝ) - s| ≤
          v₁ (WildTangentStrip.halves k l x).1 + v₂ (WildTangentStrip.halves k l x).2} ≤ T σ) :
    (sample P (k + l)).real {x | |column x j + Section811.rowSumH φ x - s| ≤ Wd x ∧
        Wd x + |Section811.rowSumH φ x| ≤ 1 / s} ≤
      exp (1 - s ^ 2) * (
        (∫ x, exp (twoTilt (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) 1 h j x)
          ∂sample P (k + l)) * T 1 +
        (∫ x, exp (twoTilt (s / sqrt ((k + l : ℕ) : ℝ)) (s ^ 2 / ((k + l : ℕ) : ℝ)) (-1) h j x)
          ∂sample P (k + l)) * T (-1)) +
      ((k + l : ℕ) : ℝ) * (M / h ^ 4) * (Cm * exp (-((s - 3 / s) ^ 2) / 2) / (s - 3 / s)) := by
  set a := s / sqrt ((k + l : ℕ) : ℝ)
  set β := s ^ 2 / ((k + l : ℕ) : ℝ)
  set t := s - 3 / s
  have sp : 0 < s := by linarith
  have hN : 0 < k + l := by omega
  have hRm : Measurable fun x : Rows (k + l) p => Section811.rowSumH φ x := by
    unfold Section811.rowSumH
    exact (Finset.measurable_sum _ fun i _ => φm.comp (measurable_pi_apply i)).div_const _
  have cm : Measurable (fun x : Rows (k + l) p => column x j) := by unfold column; fun_prop
  set E := {x : Rows (k + l) p | |column x j + Section811.rowSumH φ x - s| ≤ Wd x ∧
      Wd x + |Section811.rowSumH φ x| ≤ 1 / s}
  have Em : MeasurableSet E :=
    (measurableSet_le (((cm.add hRm).sub_const s).abs) Wm).inter
      (measurableSet_le (Wm.add hRm.abs) (measurable_const (a := 1 / s)))
  have hEB : ∀ x ∈ E, |column x j - s| ≤ Wd x + |Section811.rowSumH φ x| ∧
      Wd x + |Section811.rowSumH φ x| ≤ 1 / s := by
    rintro x ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    have := abs_sub (column x j + Section811.rowSumH φ x - s) (Section811.rowSumH φ x)
    rw [show column x j + Section811.rowSumH φ x - s - Section811.rowSumH φ x = column x j - s by
      ring] at this
    linarith
  -- good part
  have good := strip_two_tilt_sub P j (n := k + l) (by linarith) hh (fun σ hσ y => lev σ hσ y)
    (fun x => Wd x + |Section811.rowSumH φ x|) E Em hEB
  simp only at good
  have tilt (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
      ((sample P (k + l)).tilted (twoTilt a β σ h j)).real E ≤ T σ := by
    have law := sample_tilt_eq P (rowG a β σ h j) (rowG_measurable a β σ h j)
      (fun y => lev σ hσ (y j)) (k + l)
    have e : (twoTilt (n := k + l) a β σ h j) = fun x => ∑ i, rowG a β σ h j (x i) := rfl
    rw [e, law]
    refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (hT σ hσ)
    rintro x ⟨h1, h2⟩
    simp only [Set.mem_setOf_eq]
    have hc : |column x j - (s - Section811.rowSumH φ x)| ≤ Wd x := by
      rw [show column x j - (s - Section811.rowSumH φ x) =
        column x j + Section811.rowSumH φ x - s by ring]; exact h1
    have := Section811.cross_col_bound x j hN s (Section811.rowSumH φ x) (Wd x) hc
    rw [outerStat_rowSum] at this
    exact this.trans (hv x h1 h2)
  -- large part
  have s2nine : (3:ℝ) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by norm_num) s3 2
  have tlo : s / 2 ≤ t := by
    simp only [t]; rw [le_sub_iff_add_le, ← le_sub_iff_add_le']
    apply (div_le_iff₀ sp).mpr; nlinarith only [s2nine]
  have t1 : 1 ≤ t := (show 1 ≤ s / 2 by linarith only [s3]).trans tlo
  let Large : Set (Rows (k + l) p) := {x | (∃ i, h < |x i j|) ∧ t ^ 2 + 2 ≤ (column x j) ^ 2}
  have big : (sample P (k + l)).real Large ≤ ((k + l : ℕ) : ℝ) * (M / h ^ 4) * (Cm * exp (-(t ^ 2) / 2) / t) :=
    WildTangentStrip.high_observation_debit P data mills Cn j hh n4 t1 range
  have meet : E ⊆ (E ∩ {x | ∀ i, |x i j| ≤ h}) ∪ Large := by
    intro x hx
    by_cases g : ∀ i, |x i j| ≤ h
    · exact Or.inl ⟨hx, g⟩
    · apply Or.inr; push_neg at g; refine ⟨g, ?_⟩
      obtain ⟨cl, cap⟩ := hEB x hx
      have lo : s - 1 / s ≤ column x j := by have q := (abs_le.mp cl).1; linarith
      have diff : 0 ≤ s - 1 / s := by
        rw [sub_nonneg]; apply (div_le_iff₀ sp).mpr; nlinarith only [s2nine]
      have a2 := pow_le_pow_left₀ diff lo 2
      have id : (s - 1 / s) ^ 2 - (t ^ 2 + 2) = (2 * s ^ 2 - 8) / s ^ 2 := by
        simp only [t]; field_simp; ring
      have goodd : 0 ≤ (2 * s ^ 2 - 8) / s ^ 2 := div_nonneg (by nlinarith only [s2nine]) (sq_nonneg _)
      exact (by linarith only [id, goodd] : t ^ 2 + 2 ≤ (s - 1 / s) ^ 2).trans a2
  refine (measureReal_mono meet (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add ?_ big))
  refine good.trans ?_
  have z1 : 0 ≤ ∫ x, exp (twoTilt a β 1 h j x) ∂sample P (k + l) := integral_nonneg fun _ => (exp_pos _).le
  have z2 : 0 ≤ ∫ x, exp (twoTilt a β (-1) h j x) ∂sample P (k + l) :=
    integral_nonneg fun _ => (exp_pos _).le
  have u1 := mul_le_mul_of_nonneg_left (tilt 1 (Or.inl rfl)) z1
  have u2 := mul_le_mul_of_nonneg_left (tilt (-1) (Or.inr rfl)) z2
  exact mul_le_mul_of_nonneg_left (add_le_add u1 u2) (exp_pos _).le

/-- **Range Cramér for the reference moved coordinate from (M1).** The lifted coordinate
`y_j − c(y_j² − 1)` lies in the span of `(W, W² − 1)`, so `ProjCramer` with `J = {j}` bounds its
characteristic function at every frequency `|r| ≥ bC`. -/
theorem origRow_chf_le {p n : ℕ} (P : ProbabilityMeasure (Vec p)) {Cstar bC ρ : ℝ}
    (hM1 : DoubleWild.ProjCramer P Cstar bC ρ n) (hJ : 1 ≤ ⌈Cstar * Real.log (Real.exp 1 * n)⌉₊)
    (j : Fin p) (s : ℝ) (N : ℕ) (r : ℝ) (hr : bC ≤ |r|) :
    ‖chf ((P : Measure (Vec p)).map (fun y => Section811.origRow s N y j)) r‖ ≤ ρ := by
  have fm : Measurable fun y : Vec p => Section811.origRow s N y j := by
    unfold Section811.origRow; fun_prop
  have hc : Continuous fun y : ℝ => Complex.exp (↑(r * y) * Complex.I) := by fun_prop
  unfold chf
  rw [integral_map fm.aemeasurable hc.aestronglyMeasurable]
  set c := s / (2 * Real.sqrt N)
  have key := hM1 {j} (Finset.singleton_nonempty j) (by simpa using hJ)
    (fun _ => r) (fun _ => -(r * c)) (by
      simp only [Finset.sum_singleton]
      calc bC ≤ |r| := hr
        _ = √(r ^ 2) := (Real.sqrt_sq_eq_abs r).symm
        _ ≤ √(r ^ 2 + (-(r * c)) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (r * c)]))
  refine le_trans (le_of_eq ?_) key
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [Finset.sum_singleton, Section811.origRow]
  congr 1
  rw [mul_comm Complex.I]
  congr 1
  simp only [c]
  push_cast
  ring

/-- **Splitting the lifted strip width.** -/
theorem strip_width_split {s W Hc δ w₁ w₂ R₁ R₂ δ₁ δ₂ : ℝ} (s1 : 1 ≤ s) (hW : W = w₁ + w₂)
    (hW0 : 0 ≤ W) (hgate : W + |Hc| ≤ 1 / s) (hH : Hc = R₁ + R₂) (hδ : δ = δ₁ + δ₂) :
    W * (1 + |δ| / 2) + |s - Hc| * δ ^ 2 / 2 + |Hc * δ| / 2 ≤
      (5 / 4 * w₁ + (2 * s + 1 / s) * δ₁ ^ 2 + s / 2 * R₁ ^ 2) +
      (5 / 4 * w₂ + (2 * s + 1 / s) * δ₂ ^ 2 + s / 2 * R₂ ^ 2) := by
  have sp : 0 < s := by linarith
  have hHc : |Hc| ≤ 1 / s := by have := abs_nonneg Hc; linarith
  have hWs : W ≤ 1 / s := by have := abs_nonneg Hc; linarith
  have hsW : s * W ≤ 1 := by rw [le_div_iff₀ sp] at hWs; linarith
  -- W|δ|/2 ≤ (W + δ²/s)/4
  have a1 : W * |δ| / 2 ≤ (W + δ ^ 2 / s) / 4 := by
    have h0 : W * |δ| ≤ (s * W ^ 2 + δ ^ 2 / s) / 2 := by
      have : 0 ≤ (s * W - |δ|) ^ 2 / s := div_nonneg (sq_nonneg _) sp.le
      have e : (s * W - |δ|) ^ 2 / s = s * W ^ 2 - 2 * (W * |δ|) + δ ^ 2 / s := by
        field_simp; linear_combination (sq_abs δ)
      linarith
    have : s * W ^ 2 ≤ W := by nlinarith
    linarith
  -- |s − Hc| ≤ 2s
  have a2 : |s - Hc| * δ ^ 2 / 2 ≤ s * δ ^ 2 := by
    have : |s - Hc| ≤ 2 * s := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_pos sp]
      have : 1 / s ≤ s := by rw [div_le_iff₀ sp]; nlinarith
      linarith
    have := mul_le_mul_of_nonneg_right this (sq_nonneg δ)
    linarith
  -- |Hc δ|/2 ≤ (s Hc² + δ²/s)/4
  have a3 : |Hc * δ| / 2 ≤ (s * Hc ^ 2 + δ ^ 2 / s) / 4 := by
    have : 0 ≤ (s * |Hc| - |δ|) ^ 2 / s := div_nonneg (sq_nonneg _) sp.le
    have e : (s * |Hc| - |δ|) ^ 2 / s = s * Hc ^ 2 - 2 * |Hc * δ| + δ ^ 2 / s := by
      rw [abs_mul]; field_simp; linear_combination s ^ 2 * (sq_abs Hc) + (sq_abs δ)
    linarith
  have hd2 : δ ^ 2 ≤ 2 * δ₁ ^ 2 + 2 * δ₂ ^ 2 := by rw [hδ]; nlinarith [sq_nonneg (δ₁ - δ₂)]
  have hH2 : Hc ^ 2 ≤ 2 * R₁ ^ 2 + 2 * R₂ ^ 2 := by rw [hH]; nlinarith [sq_nonneg (R₁ - R₂)]
  have e1 : W * (1 + |δ| / 2) = W + W * |δ| / 2 := by ring
  rw [e1]
  have b1 : (2 * s + 1 / s) * δ ^ 2 / 2 ≤ (2 * s + 1 / s) * (δ₁ ^ 2 + δ₂ ^ 2) := by
    have h0 : 0 ≤ 2 * s + 1 / s := by positivity
    nlinarith
  have b2 : s * Hc ^ 2 / 4 ≤ s / 2 * (R₁ ^ 2 + R₂ ^ 2) := by nlinarith
  have b3 : δ ^ 2 / s / 4 + δ ^ 2 / s / 4 + s * δ ^ 2 = (2 * s + 1 / s) * δ ^ 2 / 2 := by
    field_simp; ring
  have b4 : (W + δ ^ 2 / s) / 4 = W / 4 + δ ^ 2 / s / 4 := by ring
  have b5 : (s * Hc ^ 2 + δ ^ 2 / s) / 4 = s * Hc ^ 2 / 4 + δ ^ 2 / s / 4 := by ring
  rw [hW] at a1 b4 ⊢
  linarith

/-- **The shifted outer crossing as a gate failure plus a union over columns.** -/
theorem shifted_cross_union {N p : ℕ} [NeZero p] (P : ProbabilityMeasure (Vec p)) (s : ℝ)
    (Hc Wd : Rows N p → ℝ) (Hm : Measurable Hc) (Wm : Measurable Wd) :
    (sample P N).real {x | |score x + Hc x - s| ≤ Wd x} ≤
      (sample P N).real {x | 1 / s < Wd x + |Hc x|} +
        ∑ j, (sample P N).real {x | |column x j + Hc x - s| ≤ Wd x ∧ Wd x + |Hc x| ≤ 1 / s} := by
  have hsub : {x : Rows N p | |score x + Hc x - s| ≤ Wd x} ⊆ {x | 1 / s < Wd x + |Hc x|} ∪
      ⋃ j, {x | |column x j + Hc x - s| ≤ Wd x ∧ Wd x + |Hc x| ≤ 1 / s} := by
    intro x hx
    simp only [Set.mem_setOf_eq] at hx
    by_cases hg : 1 / s < Wd x + |Hc x|
    · exact Or.inl hg
    · right
      push_neg at hg
      obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Fin p)) (column x)
      have hsc : score x = column x j := hj
      exact Set.mem_iUnion.2 ⟨j, ⟨by rw [← hsc]; exact hx, hg⟩⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_union_le _ _).trans ?_)
  exact add_le_add_left (measureReal_iUnion_fintype_le _) _

/-- Half-sample self-normalization deviation of column `j`. -/
def halfDelta {m p : ℕ} (N : ℕ) (j : Fin p) (a : Rows m p) : ℝ := (∑ i, (a i j ^ 2 - 1)) / N

/-- Half-sample row sum of `φ`. -/
def halfR {m p : ℕ} (N : ℕ) (φ : Vec p → ℝ) (a : Rows m p) : ℝ := (∑ i, φ (a i)) / sqrt N

/-- The half width of the lifted strip. -/
def stripHalf {m p : ℕ} (N : ℕ) (s : ℝ) (φ : Vec p → ℝ) (j : Fin p) (w : Rows m p → ℝ)
    (a : Rows m p) : ℝ :=
  5 / 4 * w a + (2 * s + 1 / s) * halfDelta N j a ^ 2 + s / 2 * halfR N φ a ^ 2

theorem origδ_halves {k l p : ℕ} (x : Rows (k + l) p) (j : Fin p) (hN : 0 < k + l) :
    Section811.origδ x j = halfDelta (k + l) j (WildTangentStrip.halves k l x).1 +
      halfDelta (k + l) j (WildTangentStrip.halves k l x).2 := by
  have hN' : ((k + l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  unfold Section811.origδ halfDelta
  rw [← add_div]
  have e : ∑ i, (x i j ^ 2 - 1) = ∑ i : Fin k, ((WildTangentStrip.halves k l x).1 i j ^ 2 - 1) +
      ∑ i : Fin l, ((WildTangentStrip.halves k l x).2 i j ^ 2 - 1) := by
    simp only [WildTangentStrip.halves]
    exact Fin.sum_univ_add (fun i => x i j ^ 2 - 1)
  rw [← e, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast at hN' ⊢
  rw [sub_div, div_self hN']

theorem rowSumH_halves {k l p : ℕ} (φ : Vec p → ℝ) (x : Rows (k + l) p) :
    Section811.rowSumH φ x = halfR (k + l) φ (WildTangentStrip.halves k l x).1 +
      halfR (k + l) φ (WildTangentStrip.halves k l x).2 := by
  unfold Section811.rowSumH halfR
  rw [← add_div]
  congr 1
  simp only [WildTangentStrip.halves]
  exact Fin.sum_univ_add (fun i => φ (x i))

theorem stripHalf_nonneg {m p : ℕ} (N : ℕ) {s : ℝ} (hs : 0 < s) (φ : Vec p → ℝ) (j : Fin p)
    {w : Rows m p → ℝ} (hw : ∀ a, 0 ≤ w a) (a : Rows m p) : 0 ≤ stripHalf N s φ j w a := by
  unfold stripHalf
  have := hw a
  positivity

theorem stripHalf_measurable {m p : ℕ} (N : ℕ) (s : ℝ) {φ : Vec p → ℝ} (φm : Measurable φ)
    (j : Fin p) {w : Rows m p → ℝ} (wm : Measurable w) : Measurable (stripHalf N s φ j w) := by
  unfold stripHalf halfDelta halfR
  have h1 : Measurable fun a : Rows m p => ∑ i, (a i j ^ 2 - 1) :=
    Finset.measurable_sum _ fun i _ =>
      (((measurable_pi_apply j).comp (measurable_pi_apply i)).pow_const 2).sub_const 1
  have h2 : Measurable fun a : Rows m p => ∑ i, φ (a i) :=
    Finset.measurable_sum _ fun i _ => φm.comp (measurable_pi_apply i)
  exact ((measurable_const.mul wm).add (measurable_const.mul ((h1.div_const _).pow_const 2))).add
    (measurable_const.mul ((h2.div_const _).pow_const 2))

/-- **The strip majorant of `shifted_col_cross` from half widths.** -/
theorem strip_majorant {k l p : ℕ} (s : ℝ) (s1 : 1 ≤ s) (φ : Vec p → ℝ) (j : Fin p)
    (w₁ : Rows k p → ℝ) (w₂ : Rows l p → ℝ) (wn₁ : ∀ a, 0 ≤ w₁ a) (wn₂ : ∀ b, 0 ≤ w₂ b)
    (hN : 0 < k + l) (x : Rows (k + l) p)
    (hgate : w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2 +
      |Section811.rowSumH φ x| ≤ 1 / s) :
    (w₁ (WildTangentStrip.halves k l x).1 + w₂ (WildTangentStrip.halves k l x).2) *
        (1 + |Section811.origδ x j| / 2) +
        |s - Section811.rowSumH φ x| * Section811.origδ x j ^ 2 / 2 +
        |Section811.rowSumH φ x * Section811.origδ x j| / 2 ≤
      stripHalf (k + l) s φ j w₁ (WildTangentStrip.halves k l x).1 +
        stripHalf (k + l) s φ j w₂ (WildTangentStrip.halves k l x).2 := by
  unfold stripHalf
  exact strip_width_split s1 rfl (add_nonneg (wn₁ _) (wn₂ _)) hgate (rowSumH_halves φ x)
    (origδ_halves x j hN)

end Section813
end OrdinaryWildThreeHalves
