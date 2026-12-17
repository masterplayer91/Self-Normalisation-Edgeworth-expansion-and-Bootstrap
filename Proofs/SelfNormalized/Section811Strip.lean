/-
  §8.11, the strip of the self-normalization lift.
  With the natural scale `s_j = √(D_j/n)`, `D_j = Σᵢ d_ij²`, the quadratic deviation is
  `δ_j = Σᵢ (wᵢ² - 1) d_ij²/D_j`. Then
  * `weighted_sum_sq`: `E (Σ aᵢ g(wᵢ))² = (Σ aᵢ²) E g²` for centered, a.s. bounded `g`;
  * `quadDev_natural`, `quadDev_second_moment`: `E δ_j² = (μ₄ - 1) Σᵢ d_ij⁴ / D_j²`;
  * `quadDev_tail`: `P(|δ_j| > η) ≤ (μ₄ - 1) Σᵢ d_ij⁴ / (D_j² η²)`;
  * `strip_split`: the strip `{∃ j ∈ J, |L_j - t(1+δ_j/2)| ≤ tδ_j²/2}` of `exceed_lift_sandwich`
    has probability at most `Σ_{j∈J} [P(|δ_j| > η) + P(|L_j - t(1+δ_j/2)| ≤ tη²/2)]`.
  The second term is the anti-concentration of the lifted pair `(L_j, δ_j)` along a curve,
  which comes from the (W6) Gaussian comparison.
-/
import SelfNormalized.Section811W6
import SelfNormalized.Section811Lift
import SelfNormalized.Section813Conditional

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n p : ℕ}

theorem coord_ae {ν : ProbabilityMeasure ℝ} {P : ℝ → Prop} (h : ∀ᵐ y ∂(ν : Measure ℝ), P y)
    (i : Fin n) : ∀ᵐ w ∂sample ν n, P (w i) :=
  (Measure.tendsto_eval_ae_ae (μ := fun _ : Fin n => (ν : Measure ℝ)) (i := i)).eventually h

theorem coord_bdd_integrable {ν : ProbabilityMeasure ℝ} {f : (Fin n → ℝ) → ℝ} (fm : Measurable f)
    {C : ℝ} (h : ∀ᵐ w ∂sample ν n, |f w| ≤ C) : Integrable f (sample ν n) :=
  (integrable_const C).mono' fm.aestronglyMeasurable (h.mono fun w hw => by
    rw [Real.norm_eq_abs]; exact hw)

/-- Second moment of a weighted sum of iid centered bounded terms. -/
theorem weighted_sum_sq {ν : ProbabilityMeasure ℝ} (g : ℝ → ℝ) (gm : Measurable g) {G : ℝ}
    (hg : ∀ᵐ y ∂(ν : Measure ℝ), |g y| ≤ G) (hmean : ∫ y, g y ∂(ν : Measure ℝ) = 0)
    (a : Fin n → ℝ) :
    ∫ w, (∑ i, a i * g (w i)) ^ 2 ∂sample ν n = (∑ i, a i ^ 2) * ∫ y, g y ^ 2 ∂(ν : Measure ℝ) := by
  have e : ∀ w : Fin n → ℝ, (∑ i, a i * g (w i)) ^ 2 =
      ∑ i, ∑ k, (a i * a k) * (g (w i) * g (w k)) := fun w => by
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
  simp_rw [e]
  have hint : ∀ i k, Integrable (fun w : Fin n → ℝ => (a i * a k) * (g (w i) * g (w k)))
      (sample ν n) := fun i k => by
    refine Integrable.const_mul ?_ _
    refine coord_bdd_integrable (C := G * G)
      ((gm.comp (measurable_pi_apply i)).mul (gm.comp (measurable_pi_apply k))) ?_
    filter_upwards [coord_ae hg i, coord_ae hg k] with w h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ => hint i k]
  simp_rw [fun i => integral_finset_sum (μ := sample ν n) _ fun k (_ : k ∈ univ) => hint i k,
    integral_const_mul]
  have hterm : ∀ i k, (a i * a k) * ∫ w, g (w i) * g (w k) ∂sample ν n =
      if i = k then a i ^ 2 * ∫ y, g y ^ 2 ∂(ν : Measure ℝ) else 0 := fun i k => by
    by_cases hik : i = k
    · subst hik
      simp only [if_true]
      have := Section813.pi_single (fun _ : Fin n => (ν : Measure ℝ)) i (fun y => g y * g y)
      simp only at this
      unfold sample; rw [this]; simp only [sq]
    · simp only [hik, if_false]
      have := Section813.pi_pair (fun _ : Fin n => (ν : Measure ℝ)) hik g g
      unfold sample; rw [this, hmean]; ring
  simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_mul]

theorem quadDev_natural (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev x i j ^ 2) :
    quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j =
      ∑ i, (dev x i j ^ 2 / ∑ i, dev x i j ^ 2) * (w i ^ 2 - 1) := by
  unfold quadDev quadr
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Real.sq_sqrt (by positivity)]
  have : (n:ℝ) * ((∑ i, dev x i j ^ 2) / n) = ∑ i, dev x i j ^ 2 := by field_simp
  rw [this]
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← Finset.sum_div]
  rw [div_self hD.ne', Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by ring

theorem lift_sq_moment {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) :
    ∫ y, (y ^ 2 - 1) ^ 2 ∂(ν : Measure ℝ) = (∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1 := by
  have i := weight_pow_integrable weights
  have e : ∀ y : ℝ, (y ^ 2 - 1) ^ 2 = y ^ 4 - 2 * y ^ 2 + 1 := fun y => by ring
  simp_rw [e]
  have j2 : Integrable (fun y : ℝ => 2 * y ^ 2) (ν : Measure ℝ) := (i 2).const_mul 2
  have j4 : Integrable (fun y : ℝ => y ^ 4 - 2 * y ^ 2) (ν : Measure ℝ) := (i 4).sub j2
  rw [integral_add j4 (integrable_const 1),
    integral_sub (i 4) j2, integral_const_mul, weights.2.1]
  simp; ring

theorem quadDev_second_moment {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (x : Rows n p) (j : Fin p) (hn : 0 < n) (hD : 0 < ∑ i, dev x i j ^ 2) :
    ∫ w, quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j ^ 2 ∂sample ν n =
      ((∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1) *
        ((∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2) := by
  simp_rw [quadDev_natural x _ j hn hD]
  have hg : ∀ᵐ y ∂(ν : Measure ℝ), |y ^ 2 - 1| ≤ B ^ 2 + 1 :=
    (weight_support weights).mono fun y hy => by
      have : y ^ 2 ≤ B ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg y) hy 2; rwa [sq_abs] at this
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
  have hmean : ∫ y, (y ^ 2 - 1) ∂(ν : Measure ℝ) = 0 := by
    rw [integral_sub (weight_pow_integrable weights 2) (integrable_const 1), weights.2.1]; simp
  rw [weighted_sum_sq (fun y => y ^ 2 - 1) (by fun_prop) hg hmean, lift_sq_moment weights]
  rw [mul_comm]; congr 1
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem quadDev_measurable (x : Rows n p) (s : Fin p → ℝ) (j : Fin p) :
    Measurable fun w => quadDev x s w j := by
  unfold quadDev quadr; fun_prop

/-- Chebyshev for the quadratic deviation. -/
theorem quadDev_tail {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (x : Rows n p) (j : Fin p) (hn : 0 < n) (hD : 0 < ∑ i, dev x i j ^ 2) {η : ℝ} (hη : 0 < η) :
    (sample ν n).real {w | η < |quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j|} ≤
      ((∫ y, y ^ 4 ∂(ν : Measure ℝ)) - 1) *
        ((∑ i, dev x i j ^ 4) / (∑ i, dev x i j ^ 2) ^ 2) / η ^ 2 := by
  set s := fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)
  have hb : ∀ᵐ w ∂sample ν n, |quadDev x s w j ^ 2| ≤
      (∑ i, |dev x i j ^ 2 / ∑ i, dev x i j ^ 2| * (B ^ 2 + 1)) ^ 2 := by
    have hall : ∀ᵐ w ∂sample ν n, ∀ i, |w i ^ 2 - 1| ≤ B ^ 2 + 1 := by
      rw [ae_all_iff]; intro i
      refine coord_ae (P := fun y => |y ^ 2 - 1| ≤ B ^ 2 + 1)
        ((weight_support weights).mono fun y hy => ?_) i
      have : y ^ 2 ≤ B ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg y) hy 2; rwa [sq_abs] at this
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg y]
    filter_upwards [hall] with w hw
    rw [quadDev_natural x w j hn hD, abs_of_nonneg (sq_nonneg _), ← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hw i) (abs_nonneg _)
  have hint : Integrable (fun w => quadDev x s w j ^ 2) (sample ν n) :=
    coord_bdd_integrable ((quadDev_measurable x s j).pow_const 2) hb
  have cheb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun w => sq_nonneg _) hint (η ^ 2)
  rw [quadDev_second_moment weights x j hn hD] at cheb
  have sub : {w | η < |quadDev x s w j|} ⊆ {w | η ^ 2 ≤ quadDev x s w j ^ 2} := fun w hw => by
    simp only [Set.mem_setOf_eq] at hw ⊢
    rw [← sq_abs (quadDev x s w j)]; exact pow_le_pow_left₀ hη.le hw.le 2
  rw [le_div_iff₀ (by positivity)]
  calc (sample ν n).real {w | η < |quadDev x s w j|} * η ^ 2
      ≤ (sample ν n).real {w | η ^ 2 ≤ quadDev x s w j ^ 2} * η ^ 2 := by
        exact mul_le_mul_of_nonneg_right (measureReal_mono sub (measure_ne_top _ _)) (sq_nonneg _)
    _ ≤ _ := by linarith

/-- **The strip, split.** -/
theorem strip_split (μ : Measure (Vec n)) [IsFiniteMeasure μ] (x : Rows n p) (s : Fin p → ℝ)
    (J : Finset (Fin p)) {t η : ℝ} (ht : 0 ≤ t) :
    μ.real {w | ∃ j ∈ J, |linStat x s w j - t * (1 + quadDev x s w j / 2)| ≤
        t * quadDev x s w j ^ 2 / 2} ≤
      ∑ j ∈ J, (μ.real {w | η < |quadDev x s w j|} +
        μ.real {w | |linStat x s w j - t * (1 + quadDev x s w j / 2)| ≤ t * η ^ 2 / 2}) := by
  have sub : {w | ∃ j ∈ J, |linStat x s w j - t * (1 + quadDev x s w j / 2)| ≤
      t * quadDev x s w j ^ 2 / 2} ⊆ ⋃ j ∈ J, ({w | η < |quadDev x s w j|} ∪
        {w | |linStat x s w j - t * (1 + quadDev x s w j / 2)| ≤ t * η ^ 2 / 2}) := by
    intro w hw
    obtain ⟨j, hj, h⟩ := hw
    simp only [Set.mem_iUnion, Set.mem_union, Set.mem_setOf_eq]
    refine ⟨j, hj, ?_⟩
    by_cases hq : η < |quadDev x s w j|
    · exact Or.inl hq
    · right; push_neg at hq
      have : quadDev x s w j ^ 2 ≤ η ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
      have : t * quadDev x s w j ^ 2 / 2 ≤ t * η ^ 2 / 2 := by gcongr
      linarith
  refine (measureReal_mono sub).trans ((measureReal_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun j _ => measureReal_union_le _ _))

/-- **The lifted statistic is a sum of lift rows.** With the natural scale, the strip variable
`L_j - t(1+δ_j/2)` equals `Σᵢ (aᵢ wᵢ + rᵢ (wᵢ² - 1)) - t` with `aᵢ = d_ij/√D_j`,
`rᵢ = -t d_ij²/(2D_j)`: the real form of the lift row `U = sW + r(W² - 1)` of (W6). -/
theorem lift_statistic_eq (x : Rows n p) (w : Vec n) (j : Fin p) (hn : 0 < n)
    (hD : 0 < ∑ i, dev x i j ^ 2) (t : ℝ) :
    linStat x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j -
        t * (1 + quadDev x (fun k => Real.sqrt ((∑ i, dev x i k ^ 2) / n)) w j / 2) =
      ∑ i, (dev x i j / Real.sqrt (∑ i, dev x i j ^ 2) * w i +
        (-t * dev x i j ^ 2 / (2 * ∑ i, dev x i j ^ 2)) * (w i ^ 2 - 1)) - t := by
  rw [quadDev_natural x w j hn hD]
  unfold linStat numer
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : Real.sqrt n * Real.sqrt ((∑ i, dev x i j ^ 2) / n) = Real.sqrt (∑ i, dev x i j ^ 2) := by
    rw [← Real.sqrt_mul hn'.le]; congr 1; field_simp
  simp only
  rw [hs, Finset.sum_div, Finset.sum_add_distrib]
  set D := ∑ i, dev x i j ^ 2
  have h1 : ∑ i, w i * dev x i j / Real.sqrt D = ∑ i, dev x i j / Real.sqrt D * w i :=
    Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, (-t * dev x i j ^ 2 / (2 * D)) * (w i ^ 2 - 1) =
      -(t * (∑ i, (dev x i j ^ 2 / D) * (w i ^ 2 - 1)) / 2) := by
    conv_rhs => rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2]; ring

end Section811
end OrdinaryWildThreeHalves
