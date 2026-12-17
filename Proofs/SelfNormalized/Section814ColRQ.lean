/-
  Per-column crossing with row-quadratic widths (GAP 5 fix, part 6): `colCross_le` with the
  width majorized on a good set by a row-quadratic form, and the tilted half-width means made
  explicit (`rqMean`).
-/
import SelfNormalized.Section814RowQuad

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The explicit bound of `rqHalf_tilted_mean`. -/
def rqMean (ν : ProbabilityMeasure ℝ) (B : ℝ) (a : Vec n) (θ : ℝ) (J : Finset (Fin n))
    (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) : ℝ :=
  Real.exp 2 * ∑ i ∈ J, ∫ y, ψ i y ∂(ν : Measure ℝ) +
    2 * ∑ k, (Real.exp 2 * ∑ i ∈ J, ∫ y, φ k i y ^ 2 ∂(ν : Measure ℝ) +
      (∑ i ∈ J, (|∫ y, φ k i y ∂(ν : Measure ℝ)| +
        2 * Real.exp 2 * (|θ * a i| * B) * ∫ y, |φ k i y| ∂(ν : Measure ℝ))) ^ 2)

theorem qgPhi_measurable (a β : Vec n) (s : ℝ) : ∀ k i, Measurable (qgPhi a β s k i) := by
  intro k i; unfold qgPhi; split_ifs <;> fun_prop

theorem qgPhi_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (a β : Vec n) (s : ℝ) : ∀ k i, Integrable (qgPhi a β s k i) (ν : Measure ℝ) ∧
      Integrable (fun y => qgPhi a β s k i y ^ 2) (ν : Measure ℝ) := by
  intro k i
  have hb : ∀ᵐ y ∂(ν : Measure ℝ), |y ^ 2 - 1| ≤ B ^ 2 + 1 :=
    (weight_support weights).mono fun y hy => by
      rw [abs_le]; constructor
      · nlinarith [sq_nonneg y, sq_nonneg B]
      · have : y ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hy 2
        linarith
  set c : ℝ := if k = 0 then Real.sqrt ((s + 1) / 2) * a i ^ 2 else β i / Real.sqrt 2
  have he : qgPhi a β s k i = fun y => c * (y ^ 2 - 1) := by
    funext y; unfold qgPhi; simp only [c]; split_ifs <;> ring
  rw [he]
  have hm : Measurable fun y : ℝ => c * (y ^ 2 - 1) := by fun_prop
  constructor
  · refine (integrable_const (|c| * (B ^ 2 + 1))).mono' hm.aestronglyMeasurable
      (hb.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg c)
  · refine (integrable_const ((|c| * (B ^ 2 + 1)) ^ 2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (hb.mono fun y hy => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs, abs_mul]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hy (abs_nonneg c)) 2

/-- **Per-column crossing with a row-quadratic width on a good set.** -/
theorem colCross_rq (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (a β : Vec n) (θ : ℝ) (hθ0 : 0 ≤ θ) (I : Finset (Fin n))
    {c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁) (hs : 0 < s) (hη : 0 < η)
    (hω : 0 ≤ ω₀) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hS₁ : 0 < ∑ i, onI I a i ^ 2) (hS₂ : 0 < ∑ i, onI Iᶜ a i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ i, |θ * a i| ≤ T₀) (ha : ∀ i, Ξ ^ 2 * a i ^ 2 ≤ u₁ ^ 2)
    (hτ : ∀ i, |θ * a i| * B ≤ 1)
    (Is₁ Is₂ : Finset (Fin n))
    (hI₁ : (Is₁.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI I a i ^ 2) (hI₂ : (Is₂.card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI Iᶜ a i ^ 2)
    (G : Set (Vec n)) (hG : MeasurableSet G) (V : Vec n → ℝ) (mV : Measurable V)
    (hV0 : ∀ w, 0 ≤ V w)
    (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (hψm : ∀ i, Measurable (ψ i))
    (hφm : ∀ k i, Measurable (φ k i)) (hψ0 : ∀ i y, 0 ≤ ψ i y)
    (hψ : ∀ i, Integrable (ψ i) (ν : Measure ℝ)) (hφ : ∀ k i, Integrable (φ k i) (ν : Measure ℝ))
    (hφ2 : ∀ k i, Integrable (fun y => φ k i y ^ 2) (ν : Measure ℝ))
    (hU : ∀ w ∈ G, 2 * V w ≤ rqFull ψ φ w) :
    (sample ν n).real {w | |linW a w / Real.sqrt (1 + quadQ a w) + liftSum 0 β w - s| ≤ V w ∧
        V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀ ∧ w ∈ G} ≤
      (∏ i, tiltNorm ν (θ * a i)) *
          Real.exp (-(θ * (s - s * η / 2 - s * η ^ 2 / 2 - η * ω₀ - 3 * ω₀))) *
        ((Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI Iᶜ a i ^ 2)) *
              (2 * (rqMean ν B a θ I ψ φ + rqMean ν B a θ I (fun _ _ => 0) (qgPhi a β s))) +
            Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is₂.card) +
          (Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI I a i ^ 2)) *
              (2 * (rqMean ν B a θ Iᶜ ψ φ + rqMean ν B a θ Iᶜ (fun _ _ => 0) (qgPhi a β s))) +
            Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card)) +
      Real.exp (-(θ * (s - 3 * ω₀)) - lam * η) *
        ((∫ w, Real.exp (θ * linW a w + (θ * (s + ω₀) + lam) * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (θ * linW a w + (-(θ * (s + ω₀) + lam)) * quadQ a w) ∂sample ν n) +
      Real.exp (-(lam' / 2)) *
        ((∫ w, Real.exp (0 * linW a w + lam' * quadQ a w) ∂sample ν n) +
          ∫ w, Real.exp (0 * linW a w + (-lam') * quadQ a w) ∂sample ν n) := by
  set ψ₀ : Fin n → ℝ → ℝ := fun _ _ => 0
  set φq := qgPhi a β s
  have hφqm := qgPhi_measurable a β s
  have hφqi := qgPhi_integrable weights a β s
  set V' : Vec n → ℝ := G.indicator V with hV'
  have mV' : Measurable V' := mV.indicator hG
  have hV'0 : ∀ w, 0 ≤ V' w := fun w => Set.indicator_nonneg (fun w _ => hV0 w) w
  set W₁ : Vec n → ℝ := fun w => rqHalf I ψ φ w + rqHalf I ψ₀ φq w
  set W₂ : Vec n → ℝ := fun w => rqHalf Iᶜ ψ φ w + rqHalf Iᶜ ψ₀ φq w
  have m₁ : Measurable W₁ := (rqHalf_measurable I hψm hφm).add
    (rqHalf_measurable I (fun i => measurable_const) hφqm)
  have m₂ : Measurable W₂ := (rqHalf_measurable Iᶜ hψm hφm).add
    (rqHalf_measurable Iᶜ (fun i => measurable_const) hφqm)
  have hW₁ : ∀ u v, W₁ (mergeI I u v) = W₁ u := fun u v => by
    simp only [W₁, rqHalf_merge]
  have hW₂ : ∀ u v, W₂ (mergeI I u v) = W₂ v := fun u v => by
    simp only [W₂, rqHalf_merge_compl]
  have h0₁ : ∀ w, 0 ≤ W₁ w := fun w =>
    add_nonneg (rqHalf_nonneg I φ hψ0 w) (rqHalf_nonneg I φq (fun _ _ => le_refl 0) w)
  have h0₂ : ∀ w, 0 ≤ W₂ w := fun w =>
    add_nonneg (rqHalf_nonneg Iᶜ φ hψ0 w) (rqHalf_nonneg Iᶜ φq (fun _ _ => le_refl 0) w)
  have hmaj : ∀ w, s * quadQ a w ^ 2 / 2 + (liftSum 0 β w ^ 2 + quadQ a w ^ 2) / 2 + 2 * V' w ≤
      W₁ w + W₂ w := fun w => by
    have h1 := qg_eq a β hs.le w
    have h2 := rq_split I ψ₀ φq w
    have h3 := rq_split I ψ φ w
    have h4 : 2 * V' w ≤ rqFull ψ φ w := by
      by_cases hw : w ∈ G
      · simp only [V', Set.indicator_of_mem hw]; exact hU w hw
      · simp only [V', Set.indicator_of_not_mem hw, mul_zero]
        unfold rqFull
        have := sum_nonneg fun i (_ : i ∈ univ) => hψ0 i (w i)
        have : 0 ≤ ∑ k, (∑ i, φ k i (w i)) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
        linarith
    simp only [W₁, W₂]
    linarith
  have e0 : (fun i => a i + (0 : Vec n) i) = a := funext fun i => by simp
  have i₁ : Integrable W₁ ((sample ν n).tilted (fun w => θ * linW a w)) :=
    (rqHalf_tilted_integrable weights a θ I ψ φ hφm hψ hφ2).add
      (rqHalf_tilted_integrable weights a θ I ψ₀ φq hφqm (fun i => integrable_const 0)
        (fun k i => (hφqi k i).2))
  have i₂ : Integrable W₂ ((sample ν n).tilted (fun w => θ * linW a w)) :=
    (rqHalf_tilted_integrable weights a θ Iᶜ ψ φ hφm hψ hφ2).add
      (rqHalf_tilted_integrable weights a θ Iᶜ ψ₀ φq hφqm (fun i => integrable_const 0)
        (fun k i => (hφqi k i).2))
  have h := colCross_le ν weights a 0 β θ hθ0 I hc hu₁ hs hη hω hlam hlam'
    (by rw [e0]; exact hS₁) (by rw [e0]; exact hS₂) hdampT hθa (fun i => by simpa using ha i)
    Is₁ Is₂ (by rw [e0]; exact hI₁) (by rw [e0]; exact hI₂) V' W₁ W₂ mV' m₁ m₂ hW₁ hW₂ hV'0 h0₁ h0₂
    hmaj i₁ i₂
  rw [e0] at h
  have hsub : {w | |linW a w / Real.sqrt (1 + quadQ a w) + liftSum 0 β w - s| ≤ V w ∧
      V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀ ∧ w ∈ G} ⊆
      {w | |linW a w / Real.sqrt (1 + quadQ a w) + liftSum 0 β w - s| ≤ V' w ∧
        V' w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀} := fun w ⟨h1, h2, h3, h4⟩ => by
    simp only [Set.mem_setOf_eq, V', Set.indicator_of_mem h4]; exact ⟨h1, h2, h3⟩
  refine (measureReal_mono hsub).trans (h.trans ?_)
  -- the tilted means
  have M₁ : ∫ w, 2 * W₁ w ∂(sample ν n).tilted (fun w => θ * linW a w) ≤
      2 * (rqMean ν B a θ I ψ φ + rqMean ν B a θ I ψ₀ φq) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp only [W₁]
    rw [integral_add (rqHalf_tilted_integrable weights a θ I ψ φ hφm hψ hφ2)
      (rqHalf_tilted_integrable weights a θ I ψ₀ φq hφqm (fun i => integrable_const 0)
        (fun k i => (hφqi k i).2))]
    exact add_le_add (rqHalf_tilted_mean weights a θ hτ I ψ φ hψm hφm hψ0 hψ hφ hφ2)
      (rqHalf_tilted_mean weights a θ hτ I ψ₀ φq (fun i => measurable_const) hφqm
        (fun _ _ => le_refl 0) (fun i => integrable_const 0) (fun k i => (hφqi k i).1)
        (fun k i => (hφqi k i).2))
  have M₂ : ∫ w, 2 * W₂ w ∂(sample ν n).tilted (fun w => θ * linW a w) ≤
      2 * (rqMean ν B a θ Iᶜ ψ φ + rqMean ν B a θ Iᶜ ψ₀ φq) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simp only [W₂]
    rw [integral_add (rqHalf_tilted_integrable weights a θ Iᶜ ψ φ hφm hψ hφ2)
      (rqHalf_tilted_integrable weights a θ Iᶜ ψ₀ φq hφqm (fun i => integrable_const 0)
        (fun k i => (hφqi k i).2))]
    exact add_le_add (rqHalf_tilted_mean weights a θ hτ Iᶜ ψ φ hψm hφm hψ0 hψ hφ hφ2)
      (rqHalf_tilted_mean weights a θ hτ Iᶜ ψ₀ φq (fun i => measurable_const) hφqm
        (fun _ _ => le_refl 0) (fun i => integrable_const 0) (fun k i => (hφqi k i).1)
        (fun k i => (hφqi k i).2))
  have hZ : 0 ≤ (∏ i, tiltNorm ν (θ * a i)) *
      Real.exp (-(θ * (s - s * η / 2 - s * η ^ 2 / 2 - η * ω₀ - 3 * ω₀))) :=
    mul_nonneg (tiltNorm_prod_pos ν weights θ a).le (Real.exp_pos _).le
  have hK₁ : 0 ≤ Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI Iᶜ a i ^ 2)) := by positivity
  have hK₂ : 0 ≤ Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI I a i ^ 2)) := by positivity
  have k1 := mul_le_mul_of_nonneg_left M₁ hK₁
  have k2 := mul_le_mul_of_nonneg_left M₂ hK₂
  gcongr

end Section811
end OrdinaryWildThreeHalves
