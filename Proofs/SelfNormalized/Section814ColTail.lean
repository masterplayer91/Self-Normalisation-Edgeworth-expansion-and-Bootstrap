/-
  Uniform tail of a self-normalized weighted column (tilted Chernoff bound): for a unit vector `a`
  with small entries, `P(s < linW a w / √(1 + quadQ a w)) ≤ colTailB` ≈ `2e^{-s²/2}(1 + o(1))`.
-/
import SelfNormalized.Section814XDRQ
import SelfNormalized.Section814W4Shell

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n : ℕ}

/-- Exponential Markov inequality. -/
theorem exp_markov (μ : Measure (Vec n)) [IsFiniteMeasure μ] {f : Vec n → ℝ} (hf : Measurable f)
    (hi : Integrable (fun w => Real.exp (f w)) μ) (c : ℝ) :
    μ.real {w | c < f w} ≤ Real.exp (-c) * ∫ w, Real.exp (f w) ∂μ := by
  have hEm : MeasurableSet {w | c < f w} := measurableSet_lt measurable_const hf
  have hpt : ∀ w, {w | c < f w}.indicator (fun _ => (1 : ℝ)) w ≤ Real.exp (-c) * Real.exp (f w) :=
    fun w => by
      by_cases hw : w ∈ {w | c < f w}
      · rw [Set.indicator_of_mem hw, ← Real.exp_add]
        exact Real.one_le_exp (by simp only [mem_setOf_eq] at hw; linarith)
      · rw [Set.indicator_of_not_mem hw]; positivity
  have hind : μ.real {w | c < f w} = ∫ w, {w | c < f w}.indicator (fun _ => (1 : ℝ)) w ∂μ := by
    rw [show (fun _ : Vec n => (1 : ℝ)) = 1 from rfl, integral_indicator_one hEm]
  rw [hind, ← integral_mul_left]
  exact integral_mono ((integrable_const (1 : ℝ)).indicator hEm) (hi.const_mul _) hpt

theorem sqrt_one_add_ge {Q : ℝ} (hQ : |Q| ≤ 1 / 2) : 1 + Q / 2 - Q ^ 2 / 2 ≤ Real.sqrt (1 + Q) := by
  have h1 := (abs_le.mp hQ).1
  have h2 := (abs_le.mp hQ).2
  by_cases hneg : 1 + Q / 2 - Q ^ 2 / 2 ≤ 0
  · exact hneg.trans (Real.sqrt_nonneg _)
  push_neg at hneg
  rw [show 1 + Q / 2 - Q ^ 2 / 2 = Real.sqrt ((1 + Q / 2 - Q ^ 2 / 2) ^ 2) from
    (Real.sqrt_sq hneg.le).symm]
  apply Real.sqrt_le_sqrt
  nlinarith [sq_nonneg Q, sq_nonneg (Q + 1), mul_self_nonneg (Q * Q)]

/-- **Self-normalized column tail, reduction to two exponential moments.** -/
theorem col_tail_split (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (a : Vec n)
    {s : ℝ} (hs : 0 < s) :
    (sample ν n).real {w | s < linW a w / Real.sqrt (1 + quadQ a w)} ≤
      (sample ν n).real {w | 1 / 2 < |quadQ a w|} +
        Real.exp (-(s * s)) * ((∫ w, Real.exp (s * linW a w + (-(s * (s / 4)))
          * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (s * linW a w + (-(s * (3 * s / 4))) * quadQ a w) ∂sample ν n) := by
  have mL := linW_measurable a
  have mQ := quadQ_measurable a
  have hsub : {w | s < linW a w / Real.sqrt (1 + quadQ a w)} ⊆
      {w | 1 / 2 < |quadQ a w|} ∪ ({w | s * s < s * linW a w + (-(s * (s / 4))) * quadQ a w} ∪
        {w | s * s < s * linW a w + (-(s * (3 * s / 4))) * quadQ a w}) := by
    intro w hw
    simp only [mem_setOf_eq] at hw
    by_cases hq : 1 / 2 < |quadQ a w|
    · exact Or.inl hq
    push_neg at hq
    right
    set Q := quadQ a w
    set L := linW a w
    have hsq := sqrt_one_add_ge hq
    have hpos : 0 < Real.sqrt (1 + Q) := Real.sqrt_pos.mpr (by linarith [(abs_le.mp hq).1])
    have hL : s * Real.sqrt (1 + Q) < L := by rwa [lt_div_iff₀ hpos] at hw
    have hQ2 : Q ^ 2 ≤ |Q| / 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg Q]
    have hL2 : s + s * Q / 2 - s * |Q| / 4 < L := by
      have : s * (1 + Q / 2 - Q ^ 2 / 2) ≤ s * Real.sqrt (1 + Q) := mul_le_mul_of_nonneg_left hsq hs.le
      nlinarith
    rcases abs_cases Q with ⟨h, h0⟩ | ⟨h, h0⟩
    · left; simp only [mem_setOf_eq]; rw [h] at hL2; nlinarith
    · right; simp only [mem_setOf_eq]; rw [h] at hL2; nlinarith
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measureReal_union_le _ _).trans ?_
  rw [mul_add]
  exact add_le_add
    (exp_markov _ ((mL.const_mul s).add (mQ.const_mul _)) (quad_mgf_integrable ν weights _ _ a) _)
    (exp_markov _ ((mL.const_mul s).add (mQ.const_mul _)) (quad_mgf_integrable ν weights _ _ a) _)

/-- The explicit tail bound. -/
def colTailB (B s ε : ℝ) : ℝ :=
  2 * Real.exp (-(s ^ 2 / 2) + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * ε +
    s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2) +
    2 * Real.exp (-(1 / (16 * ((B ^ 2 + 1) ^ 2 * ε ^ 2))))

/-- **Uniform self-normalized column tail.** For `Σ aᵢ² = 1`, `|aᵢ| ≤ ε` and the tilt conditions. -/
theorem col_tail_le (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (a : Vec n) {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hunit : ∑ i, a i ^ 2 = 1)
    (ha : ∀ i, |a i| ≤ ε) (hτ : s * ε * B ≤ 1) (hκ : s ^ 2 * ε ^ 2 * (B ^ 2 + 1) ≤ 1) :
    (sample ν n).real {w | s < linW a w / Real.sqrt (1 + quadQ a w)} ≤ colTailB B s ε := by
  have h := col_tail_split ν weights a hs
  have hτ' : ∀ i, |s * a i| * B ≤ 1 := fun i => by
    rw [abs_mul, abs_of_pos hs]
    calc s * |a i| * B ≤ s * ε * B := by gcongr; exact ha i
      _ ≤ 1 := hτ
  have ha2 : ∀ i, a i ^ 2 ≤ ε ^ 2 := fun i => by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
  have hκ' : ∀ κ, 0 ≤ κ → κ ≤ s → ∀ i, |(-(s * κ)) * a i ^ 2| * (B ^ 2 + 1) ≤ 1 := fun κ h0 h1 i => by
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hs.le h0), abs_of_nonneg (sq_nonneg _)]
    calc s * κ * a i ^ 2 * (B ^ 2 + 1) ≤ s * s * ε ^ 2 * (B ^ 2 + 1) := by
          have := ha2 i
          have hB2 : 0 ≤ B ^ 2 + 1 := by positivity
          have : κ * a i ^ 2 ≤ s * ε ^ 2 := mul_le_mul h1 this (sq_nonneg _) hs.le
          have := mul_le_mul_of_nonneg_left this hs.le
          nlinarith
      _ = s ^ 2 * ε ^ 2 * (B ^ 2 + 1) := by ring
      _ ≤ 1 := hκ
  have s3 : ∑ i, |a i| ^ 3 ≤ ε := by
    calc ∑ i, |a i| ^ 3 ≤ ∑ i, ε * a i ^ 2 := sum_le_sum fun i _ => by
          rw [show |a i| ^ 3 = |a i| * |a i| ^ 2 by ring, sq_abs]
          exact mul_le_mul_of_nonneg_right (ha i) (sq_nonneg _)
      _ = ε := by rw [← mul_sum, hunit, mul_one]
  have s4 : ∑ i, a i ^ 4 ≤ ε ^ 2 := by
    calc ∑ i, a i ^ 4 ≤ ∑ i, ε ^ 2 * a i ^ 2 := sum_le_sum fun i _ => by
          rw [show a i ^ 4 = a i ^ 2 * a i ^ 2 by ring]
          exact mul_le_mul_of_nonneg_right (ha2 i) (sq_nonneg _)
      _ = ε ^ 2 := by rw [← mul_sum, hunit, mul_one]
  have hZ := tiltNorm_prod_le weights hB s a hτ'
  rw [hunit, mul_one, abs_of_pos hs] at hZ
  have mgf : ∀ κ, 0 ≤ κ → κ ≤ s →
      ∫ w, Real.exp (s * linW a w + (-(s * κ)) * quadQ a w) ∂sample ν n ≤
        Real.exp (s ^ 2 / 2 + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * ε +
          s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2) := fun κ h0 h1 => by
    have q := quad_mgf_le ν weights hB s (-(s * κ)) a hτ' (hκ' κ h0 h1)
    refine q.trans ?_
    have hZ0 : 0 ≤ ∏ i, tiltNorm ν (s * a i) :=
      prod_nonneg fun i _ => (tiltNorm_pos ν _ weights).le
    calc (∏ i, tiltNorm ν (s * a i)) * Real.exp ((-(s * κ)) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4 +
          |-(s * κ)| * |s| * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |a i| ^ 3)
        ≤ Real.exp (s ^ 2 / 2 + s ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3) *
          Real.exp (s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2 +
            s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ε) := by
          refine mul_le_mul hZ (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (Real.exp_pos _).le
          rw [abs_neg, abs_of_nonneg (mul_nonneg hs.le h0), abs_of_pos hs]
          have hk2 : (s * κ) ^ 2 ≤ s ^ 4 := by
            rw [show s ^ 4 = (s * s) ^ 2 by ring]
            exact pow_le_pow_left₀ (mul_nonneg hs.le h0) (mul_le_mul_of_nonneg_left h1 hs.le) 2
          have hk : s * κ * s ≤ s ^ 3 := by nlinarith
          have hc : 0 ≤ 2 * Real.exp 1 * B * (B ^ 2 + 1) := by positivity
          have hs4 : 0 ≤ ∑ i, a i ^ 4 := sum_nonneg fun i _ => by positivity
          have hs3 : 0 ≤ ∑ i, |a i| ^ 3 := sum_nonneg fun i _ => by positivity
          rw [neg_sq]
          have e1 : (s * κ) ^ 2 * (B ^ 2 + 1) ^ 2 * ∑ i, a i ^ 4 ≤ s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2 := by
            have := mul_le_mul hk2 s4 hs4 (by positivity)
            nlinarith [sq_nonneg (B ^ 2 + 1)]
          have e2 : s * κ * s * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ∑ i, |a i| ^ 3 ≤
              s ^ 3 * (2 * Real.exp 1 * B * (B ^ 2 + 1)) * ε := by
            have := mul_le_mul hk s3 hs3 (by positivity)
            nlinarith
          linarith
      _ ≤ _ := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have : s ^ 3 * B ^ 3 * ∑ i, |a i| ^ 3 ≤ s ^ 3 * B ^ 3 * ε :=
            mul_le_mul_of_nonneg_left s3 (by positivity)
          nlinarith
  have hq := half_tail ν weights hB a (M := ε ^ 2) (by positivity) ha2 s4
  have m1 := mgf (s / 4) (by positivity) (by linarith)
  have m2 := mgf (3 * s / 4) (by positivity) (by linarith)
  refine h.trans ?_
  unfold colTailB
  have he : Real.exp (-(s * s)) * (Real.exp (s ^ 2 / 2 + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) *
      s ^ 3 * ε + s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2) + Real.exp (s ^ 2 / 2 +
      (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * ε + s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2)) =
      2 * Real.exp (-(s ^ 2 / 2) + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * ε +
        s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2) := by
    rw [← two_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
  have hm : Real.exp (-(s * s)) * ((∫ w, Real.exp (s * linW a w + (-(s * (s / 4))) * quadQ a w)
      ∂sample ν n) + ∫ w, Real.exp (s * linW a w + (-(s * (3 * s / 4))) * quadQ a w) ∂sample ν n) ≤
      2 * Real.exp (-(s ^ 2 / 2) + (B ^ 3 + 2 * Real.exp 1 * B * (B ^ 2 + 1)) * s ^ 3 * ε +
        s ^ 4 * (B ^ 2 + 1) ^ 2 * ε ^ 2) := by
    rw [← he]
    exact mul_le_mul_of_nonneg_left (add_le_add m1 m2) (Real.exp_pos _).le
  linarith

end Section811
end OrdinaryWildThreeHalves

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

/-- **Named input (Lemma 8.13.4 / [10]).** For good outer multipliers, the double-resample tail
of a marked column at the level `s` is at most `envT j` (terminal scalar self-normalized
large-deviation bound; same citation as `MarkedStripEnvelope`). -/
def MarkedTailEnvelope (ν : ProbabilityMeasure ℝ) (x : Rows n p) (τ s : ℝ) (bad : Set (Vec n))
    (envT : Fin p → ℝ) : Prop :=
  ∀ w ∉ bad, ∀ j, marked x τ j →
    (sample ν n).real {w' | s < column (resample (resample x w) w') j} ≤ envT j

/-- Tail size of an unmarked column. -/
def tailEps (B : ℝ) (x : Rows n p) (τ : ℝ) (j : Fin p) : ℝ :=
  Real.sqrt (16 * B ^ 2 * (4 * τ ^ 2) / ∑ i, dev x i j ^ 2)

open scoped Classical in
/-- Deterministic column tails: Chernoff for unmarked, envelope for marked columns. -/
def colTailQ (B s : ℝ) (x : Rows n p) (τ : ℝ) (envT : Fin p → ℝ) (j : Fin p) : ℝ :=
  if marked x τ j then envT j else colTailB B s (tailEps B x τ j)

/-- **`ColTailEnv` from data.** -/
theorem colTailEnv_of (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 < B)
    (hn : 0 < n) (x : Rows n p) {τ s : ℝ} (hτ : 0 < τ) (hs : 0 < s) {bad : Set (Vec n)}
    {envT : Fin p → ℝ} (henv : MarkedTailEnvelope ν x τ s bad envT)
    (hw : ∀ w ∉ bad, ∀ i, |w i| ≤ B)
    (hQ : ∀ w ∉ bad, ∀ j, |quadQ (colA x j) w| ≤ 1 / 2)
    (hL : ∀ w ∉ bad, ∀ j, |linW (colA x j) w| ≤ Real.sqrt n / 2)
    (hD : ∀ j, 0 < ∑ i, dev x i j ^ 2)
    (htilt : ∀ j, ¬ marked x τ j → s * tailEps B x τ j * B ≤ 1 ∧
      s ^ 2 * tailEps B x τ j ^ 2 * (B ^ 2 + 1) ≤ 1) :
    ColTailEnv ν x s bad (colTailQ B s x τ envT) := by
  classical
  intro w hwb j
  unfold colTailQ
  split_ifs with hm
  · exact henv w hwb j hm
  · have hum : ∀ i, |x i j| ≤ τ := fun i => by
      by_contra h; push_neg at h; exact hm ⟨i, h⟩
    set y := resample x w
    have hDy : (∑ i, dev x i j ^ 2) / 4 ≤ ∑ i, dev y i j ^ 2 :=
      resample_norm_good x j hn (hD j) w (hQ w hwb j) (hL w hwb j)
    have hD4 : 0 < (∑ i, dev x i j ^ 2) / 4 := by have := hD j; positivity
    have hDy0 : 0 < ∑ i, dev y i j ^ 2 := lt_of_lt_of_le hD4 hDy
    have hent : ∀ i, |colA y j i| ≤ tailEps B x τ j := fun i => by
      have h1 := colA_resample_sq_le x w j hn (hw w hwb) (dev_sq_le_of_unmarked x j hum) hD4 hDy i
      have e : 4 * B ^ 2 * (4 * τ ^ 2) / ((∑ i, dev x i j ^ 2) / 4) =
          16 * B ^ 2 * (4 * τ ^ 2) / ∑ i, dev x i j ^ 2 := by
        field_simp; ring
      rw [e] at h1
      unfold tailEps
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    have hε : 0 < tailEps B x τ j := by
      unfold tailEps; apply Real.sqrt_pos.mpr; have := hD j; positivity
    have hcol : ∀ w', column (resample y w') j = linW (colA y j) w' / Real.sqrt (1 + quadQ (colA y j) w') :=
      fun w' => column_eq_lin y w' j hDy0
    simp only [hcol]
    exact col_tail_le ν weights hB.le (colA y j) hs hε (colA_sq_sum y j hDy0) hent
      (htilt j hm).1 (htilt j hm).2

end Section811
end OrdinaryWildThreeHalves
