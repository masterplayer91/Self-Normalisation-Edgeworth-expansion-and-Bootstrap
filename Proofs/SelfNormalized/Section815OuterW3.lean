/-
  Outer W3, generic reduction: an x-level shift that is a first-order expansion in finitely many
  row averages, with a weighted quadratic remainder, equals a constant plus `rowSumH φ` up to
  half-sample measurable widths.
-/
import SelfNormalized.Section815TiltMoments
import SelfNormalized.Section812MovedFull

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-- Centred row sum of `ψ` over a block of rows. -/
def cSum {m : ℕ} (ψ : Vec p → ℝ) (μ : ℝ) (a : Rows m p) : ℝ := ∑ i, (ψ (a i) - μ)

theorem cSum_halves {k l : ℕ} (ψ : Vec p → ℝ) (μ : ℝ) (x : Rows (k + l) p) :
    cSum ψ μ x = cSum ψ μ (WildTangentStrip.halves k l x).1 +
      cSum ψ μ (WildTangentStrip.halves k l x).2 := by
  unfold cSum
  simp only [WildTangentStrip.halves]
  exact Fin.sum_univ_add (fun i => ψ (x i) - μ)

/-- Half width from a weighted family of squared centred averages. -/
def sqHalf {m : ℕ} (N : ℕ) (ψ : ι → Vec p → ℝ) (μ w : ι → ℝ) (a : Rows m p) : ℝ :=
  ∑ k, w k * (2 * (cSum (ψ k) (μ k) a / N) ^ 2)

theorem sqHalf_nonneg {m : ℕ} (N : ℕ) (ψ : ι → Vec p → ℝ) (μ : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (a : Rows m p) : 0 ≤ sqHalf N ψ μ w a :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (by positivity)

theorem sqHalf_measurable {m : ℕ} (N : ℕ) {ψ : ι → Vec p → ℝ} (hψ : ∀ k, Measurable (ψ k))
    (μ w : ι → ℝ) : Measurable (sqHalf (m := m) N ψ μ w) := by
  unfold sqHalf cSum
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_const.mul
    (((Finset.measurable_sum _ fun i _ => ((hψ k).comp (measurable_pi_apply i)).sub_const _).div_const
      _).pow_const 2))

/-- The linear part as a row sum. -/
def linPhi (N : ℕ) (ψ : ι → Vec p → ℝ) (μ c : ι → ℝ) (y : Vec p) : ℝ :=
  (∑ k, c k * (ψ k y - μ k)) / sqrt N

theorem rowSumH_linPhi {N : ℕ} (hN : 0 < N) (ψ : ι → Vec p → ℝ) (μ c : ι → ℝ) (x : Rows N p) :
    Section811.rowSumH (linPhi N ψ μ c) x = ∑ k, c k * (cSum (ψ k) (μ k) x / N) := by
  have hs : sqrt (N : ℝ) * sqrt N = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hs0 : sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hN)).ne'
  unfold Section811.rowSumH linPhi cSum
  rw [← Finset.sum_div, Finset.sum_comm, div_div, hs, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum, mul_div_assoc]

/-- **Outer W3, generic form.** -/
theorem outer_w3_generic {k l : ℕ} (hN : 0 < k + l) (ψ : ι → Vec p → ℝ) (μ c w : ι → ℝ)
    (hw : ∀ k, 0 ≤ w k) (H : Rows (k + l) p → ℝ) (c₀ : ℝ) (x : Rows (k + l) p)
    (hx : |H x - c₀ - ∑ i, c i * (cSum (ψ i) (μ i) x / (k + l : ℕ))| ≤
      ∑ i, w i * (cSum (ψ i) (μ i) x / (k + l : ℕ)) ^ 2) :
    |H x - c₀ - Section811.rowSumH (linPhi (k + l) ψ μ c) x| ≤
      sqHalf (k + l) ψ μ w (WildTangentStrip.halves k l x).1 +
        sqHalf (k + l) ψ μ w (WildTangentStrip.halves k l x).2 := by
  rw [rowSumH_linPhi hN]
  refine hx.trans ?_
  unfold sqHalf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cSum_halves (ψ i) (μ i) x, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (hw i)
  set a := cSum (ψ i) (μ i) (WildTangentStrip.halves k l x).1 / ((k + l : ℕ) : ℝ)
  set b := cSum (ψ i) (μ i) (WildTangentStrip.halves k l x).2 / ((k + l : ℕ) : ℝ)
  have e : (cSum (ψ i) (μ i) (WildTangentStrip.halves k l x).1 +
      cSum (ψ i) (μ i) (WildTangentStrip.halves k l x).2) / ((k + l : ℕ) : ℝ) = a + b := by
    simp only [a, b]; rw [add_div]
  rw [e]
  nlinarith [sq_nonneg (a - b)]

/-- **Quantile linearization.** If `G(t₁) = β`, `G(t₀) = a`, the slope is at least `f₀` between
them and the density is `K`-Lipschitz near `t₀`, then
`|t₁ − t₀ − (β − a)/g(t₀)| ≤ K (β − a)²/(f₀² g(t₀))`. -/
theorem quantile_lin {G g : ℝ → ℝ} {t₀ t₁ a β f₀ K R : ℝ} (hK : 0 ≤ K)
    (hG : ∀ x, HasDerivAt G (g x) x) (hg : ∀ x, |x - t₀| ≤ R → |g x - g t₀| ≤ K * |x - t₀|)
    (hf : 0 < f₀) (hg0 : 0 < g t₀) (h₀ : G t₀ = a) (h₁ : G t₁ = β)
    (hslope : f₀ * |t₁ - t₀| ≤ |β - a|) (hR : |t₁ - t₀| ≤ R) :
    |t₁ - t₀ - (β - a) / g t₀| ≤ K * (β - a) ^ 2 / (f₀ ^ 2 * g t₀) := by
  have ht := Section811.shift_taylor_loc hK hG hg t₀ (t₁ - t₀) (by simpa using hR)
  rw [show t₀ + (t₁ - t₀) = t₁ by ring, h₀, h₁, sub_self, abs_zero, zero_add] at ht
  -- |β − a − δ g| ≤ K δ², δ = t₁ − t₀
  set δ := t₁ - t₀
  have hδ : |δ| ≤ |β - a| / f₀ := by rw [le_div_iff₀ hf]; linarith
  have hδ2 : δ ^ 2 ≤ (β - a) ^ 2 / f₀ ^ 2 := by
    have := pow_le_pow_left₀ (abs_nonneg δ) hδ 2
    rwa [sq_abs, div_pow, sq_abs] at this
  have e : δ - (β - a) / g t₀ = -(β - a - δ * g t₀) / g t₀ := by field_simp
  rw [e, abs_div, abs_neg, abs_of_pos hg0,
    show K * (β - a) ^ 2 / (f₀ ^ 2 * g t₀) = (K * (β - a) ^ 2 / f₀ ^ 2) / g t₀ by
      rw [div_div], div_le_div_iff_of_pos_right hg0]
  calc |β - a - δ * g t₀| ≤ K * |δ| * |δ| := ht
    _ = K * δ ^ 2 := by rw [mul_assoc, ← sq, sq_abs]
    _ ≤ K * ((β - a) ^ 2 / f₀ ^ 2) := mul_le_mul_of_nonneg_left hδ2 hK
    _ = K * (β - a) ^ 2 / f₀ ^ 2 := by ring

/-- **Outer level shift, split.** With `H = s − t_β + h(t_β)`, `β − a = −sh + e`, the quantile
linearization error `Q`, the `t`-Lipschitz constant `Lh` of the centre, and linear parts `ℓh, ℓs`
of `h(t_a) − h_pop` and `sh/g`, the shift is `s − t_a + h_pop + ℓh + ℓs` up to the sum of errors. -/
theorem outer_shift_split {s tβ ta a β g sh e hβ ha hpop ℓh ℓs Q Lh rh rs : ℝ} (hg : 0 < g)
    (hβa : β - a = -sh + e) (hQ : |tβ - ta - (β - a) / g| ≤ Q)
    (hL : |hβ - ha| ≤ Lh * |tβ - ta|) (hh : |ha - hpop - ℓh| ≤ rh) (hs : |sh / g - ℓs| ≤ rs) :
    |(s - tβ + hβ) - (s - ta + hpop) - (ℓh + ℓs)| ≤
      Q + |e| / g + Lh * |tβ - ta| + rh + rs := by
  have e1 : (s - tβ + hβ) - (s - ta + hpop) - (ℓh + ℓs) =
      -(tβ - ta - (β - a) / g) + -(e / g) + (hβ - ha) + (ha - hpop - ℓh) + (sh / g - ℓs) := by
    rw [hβa]; field_simp; ring
  rw [e1]
  have h1 := abs_add (-(tβ - ta - (β - a) / g) + -(e / g) + (hβ - ha) + (ha - hpop - ℓh))
    (sh / g - ℓs)
  have h2 := abs_add (-(tβ - ta - (β - a) / g) + -(e / g) + (hβ - ha)) (ha - hpop - ℓh)
  have h3 := abs_add (-(tβ - ta - (β - a) / g) + -(e / g)) (hβ - ha)
  have h4 := abs_add (-(tβ - ta - (β - a) / g)) (-(e / g))
  rw [abs_neg, abs_neg, abs_div, abs_of_pos hg] at h4
  linarith

/-- **Outer W3 assembled (pointwise).** Constants: `ta` the population quantile at `a`, `hpop`
and `shpop` the population centre and shift. `ℓ` is the row-sum linear part of the centre. -/
theorem outer_w3_point {s a ta g f₀ Kq Lh hpop shpop : ℝ} (hg : 0 < g) (hf : 0 < f₀)
    (hLh : 0 ≤ Lh) (hKq : 0 ≤ Kq)
    {H tβ hβ ha β sh e ℓ r q ε : ℝ}
    (hH : H = s - tβ + hβ) (hβa : β - a = -sh + e)
    (hQ : |tβ - ta - (β - a) / g| ≤ Kq * (β - a) ^ 2)
    (hL : |hβ - ha| ≤ Lh * |tβ - ta|) (ht : |tβ - ta| ≤ |β - a| / f₀)
    (hh : |ha - hpop - ℓ| ≤ r) (hs : |sh - shpop| ≤ q) (he : |e| ≤ ε) :
    |H - (s - ta + hpop + shpop / g) - ℓ| ≤
      Kq * (4 * shpop ^ 2 + 4 * q ^ 2 + 2 * ε ^ 2) + ε / g +
        Lh * ((|shpop| + q + ε) / f₀) + r + q / g := by
  have hs' : |sh / g - (shpop / g)| ≤ q / g := by
    rw [← sub_div, abs_div, abs_of_pos hg]; exact div_le_div_of_nonneg_right hs hg.le
  have key := outer_shift_split (s := s) (ℓh := ℓ) (ℓs := shpop / g) hg hβa hQ hL hh hs'
  have e1 : H - (s - ta + hpop + shpop / g) - ℓ = (s - tβ + hβ) - (s - ta + hpop) - (ℓ + shpop / g) := by
    rw [hH]; ring
  rw [e1]
  refine key.trans ?_
  have hβ2 : (β - a) ^ 2 ≤ 4 * shpop ^ 2 + 4 * q ^ 2 + 2 * ε ^ 2 := by
    rw [hβa]
    have h1 : |sh| ≤ |shpop| + q := by
      have := abs_sub_abs_le_abs_sub sh shpop; linarith
    have h2 : (-sh + e) ^ 2 ≤ 2 * sh ^ 2 + 2 * e ^ 2 := by nlinarith [sq_nonneg (sh + e)]
    have h3 : sh ^ 2 ≤ 2 * shpop ^ 2 + 2 * q ^ 2 := by
      have hq0 : 0 ≤ q := (abs_nonneg _).trans hs
      have : sh ^ 2 ≤ (|shpop| + q) ^ 2 := by
        rw [← sq_abs sh]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      nlinarith [sq_abs shpop, sq_nonneg (|shpop| - q)]
    have h4 : e ^ 2 ≤ ε ^ 2 := by
      rw [← sq_abs e]; exact pow_le_pow_left₀ (abs_nonneg _) he 2
    linarith
  have hβ1 : |β - a| ≤ |shpop| + q + ε := by
    rw [hβa]
    have := abs_add (-sh) e
    rw [abs_neg] at this
    have h1 : |sh| ≤ |shpop| + q := by
      have := abs_sub_abs_le_abs_sub sh shpop; linarith
    linarith
  have t1 : Kq * (β - a) ^ 2 ≤ Kq * (4 * shpop ^ 2 + 4 * q ^ 2 + 2 * ε ^ 2) :=
    mul_le_mul_of_nonneg_left hβ2 hKq
  have t2 : Lh * |tβ - ta| ≤ Lh * ((|shpop| + q + ε) / f₀) :=
    mul_le_mul_of_nonneg_left (ht.trans (div_le_div_of_nonneg_right hβ1 hf.le)) hLh
  have t3 : |-sh + e - (β - a)| = 0 := by rw [hβa]; simp
  have hee : |e| / g ≤ ε / g := div_le_div_of_nonneg_right he hg.le
  linarith

/-- **Outer crossing event reduced to the shifted crossing.** -/
theorem crossing_of_w3 {n : ℕ} [NeZero p] (μ : Measure (Rows n p)) [IsFiniteMeasure μ]
    (H W V Hc : Rows n p → ℝ) (c₀ s : ℝ) (B : Set (Rows n p))
    (hW : ∀ x ∉ B, |H x - c₀ - Hc x| + 2 * W x ≤ V x) :
    μ.real {x | |score x + H x - s| ≤ 2 * W x} ≤
      μ.real B + μ.real {x | |score x + Hc x - (s - c₀)| ≤ V x} := by
  refine (measureReal_mono (?_ : _ ⊆ B ∪ {x | |score x + Hc x - (s - c₀)| ≤ V x})
    (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro x hx
  by_cases hB : x ∈ B
  · exact Or.inl hB
  · right
    simp only [Set.mem_setOf_eq] at hx ⊢
    have h := hW x hB
    have e : score x + Hc x - (s - c₀) = (score x + H x - s) - (H x - c₀ - Hc x) := by ring
    rw [e]
    have := abs_sub (score x + H x - s) (H x - c₀ - Hc x)
    linarith

/-- Half width from a weighted family of absolute centred averages. -/
def absHalf {m : ℕ} (N : ℕ) (ψ : ι → Vec p → ℝ) (μ w : ι → ℝ) (a : Rows m p) : ℝ :=
  ∑ k, w k * |cSum (ψ k) (μ k) a / N|

theorem absHalf_nonneg {m : ℕ} (N : ℕ) (ψ : ι → Vec p → ℝ) (μ : ι → ℝ) {w : ι → ℝ}
    (hw : ∀ k, 0 ≤ w k) (a : Rows m p) : 0 ≤ absHalf N ψ μ w a :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (abs_nonneg _)

theorem absHalf_measurable {m : ℕ} (N : ℕ) {ψ : ι → Vec p → ℝ} (hψ : ∀ k, Measurable (ψ k))
    (μ w : ι → ℝ) : Measurable (absHalf (m := m) N ψ μ w) := by
  unfold absHalf cSum
  exact Finset.measurable_sum _ fun k _ => measurable_const.mul
    (((Finset.measurable_sum _ fun i _ => ((hψ k).comp (measurable_pi_apply i)).sub_const _).div_const
      _).abs)

/-- **Lipschitz-in-averages fluctuation, half split.** -/
theorem outer_abs_generic {k l : ℕ} (ψ : ι → Vec p → ℝ) (μ w : ι → ℝ) (hw : ∀ k, 0 ≤ w k)
    (G : Rows (k + l) p → ℝ) (G₀ : ℝ) (x : Rows (k + l) p)
    (hx : |G x - G₀| ≤ ∑ i, w i * |cSum (ψ i) (μ i) x / (k + l : ℕ)|) :
    |G x - G₀| ≤ absHalf (k + l) ψ μ w (WildTangentStrip.halves k l x).1 +
      absHalf (k + l) ψ μ w (WildTangentStrip.halves k l x).2 := by
  refine hx.trans ?_
  unfold absHalf
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [cSum_halves (ψ i) (μ i) x, ← mul_add, add_div]
  exact mul_le_mul_of_nonneg_left (abs_add _ _) (hw i)

end Section813
end OrdinaryWildThreeHalves
