/-
  Per-column weight crossing for a bundled good row-quadratic width, with `rqMean` replaced by
  `Kθ · rqVar`, and the summed crossing over the candidate columns `T` (hX-type bound).
-/
import SelfNormalized.Section814DelWRQ
import SelfNormalized.Section814WeightMax

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n p : ℕ}

/-- The right side of `colCross_rq` with the width means `R₁, R₂` as parameters. -/
def crossRHS (ν : ProbabilityMeasure ℝ) (B : ℝ) (a β : Vec n) (θ : ℝ) (I : Finset (Fin n))
    (c u₁ s η ω₀ lam lam' : ℝ) (Is₁ Is₂ : Finset (Fin n)) (R₁ R₂ : ℝ) : ℝ :=
  (∏ i, tiltNorm ν (θ * a i)) *
      Real.exp (-(θ * (s - s * η / 2 - s * η ^ 2 / 2 - η * ω₀ - 3 * ω₀))) *
    ((Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI Iᶜ a i ^ 2)) *
          (2 * (R₁ + rqMean ν B a θ I (fun _ _ => 0) (qgPhi a β s))) +
        Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is₂.card) +
      (Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI I a i ^ 2)) *
          (2 * (R₂ + rqMean ν B a θ Iᶜ (fun _ _ => 0) (qgPhi a β s))) +
        Real.exp (1 / 2) * Real.exp (-(c * u₁ ^ 2)) ^ Is₁.card)) +
    Real.exp (-(θ * (s - 3 * ω₀)) - lam * η) *
      ((∫ w, Real.exp (θ * linW a w + (θ * (s + ω₀) + lam) * quadQ a w) ∂sample ν n) +
        ∫ w, Real.exp (θ * linW a w + (-(θ * (s + ω₀) + lam)) * quadQ a w) ∂sample ν n) +
    Real.exp (-(lam' / 2)) *
      ((∫ w, Real.exp (0 * linW a w + lam' * quadQ a w) ∂sample ν n) +
        ∫ w, Real.exp (0 * linW a w + (-lam') * quadQ a w) ∂sample ν n)

theorem crossRHS_mono (ν : ProbabilityMeasure ℝ) (B : ℝ) (a β : Vec n) (θ : ℝ)
    (I : Finset (Fin n)) (c u₁ s η ω₀ lam lam' : ℝ) (Is₁ Is₂ : Finset (Fin n)) {R₁ R₂ R₁' R₂' : ℝ}
    (h₁ : R₁ ≤ R₁') (h₂ : R₂ ≤ R₂') :
    crossRHS ν B a β θ I c u₁ s η ω₀ lam lam' Is₁ Is₂ R₁ R₂ ≤
      crossRHS ν B a β θ I c u₁ s η ω₀ lam lam' Is₁ Is₂ R₁' R₂' := by
  unfold crossRHS
  have hP : 0 ≤ ∏ i, tiltNorm ν (θ * a i) := prod_nonneg fun i _ => by
    unfold tiltNorm; exact integral_nonneg fun y => (Real.exp_pos _).le
  have hE := Real.exp_pos (-(θ * (s - s * η / 2 - s * η ^ 2 / 2 - η * ω₀ - 3 * ω₀)))
  have c1 : 0 ≤ Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI Iᶜ a i ^ 2)) := by positivity
  have c2 : 0 ≤ Real.exp (1 / 2) / Real.sqrt (2 * (c * ∑ i, onI I a i ^ 2)) := by positivity
  gcongr

/-- **Column crossing for a good bundled width.** -/
theorem colCross_rqVar (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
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
    (hV0 : ∀ w, 0 ≤ V w) (F : RQ n) (hF : F.Good ν)
    (hU : ∀ w ∈ G, 2 * V w ≤ F.eval w) :
    (sample ν n).real {w | |linW a w / Real.sqrt (1 + quadQ a w) + liftSum 0 β w - s| ≤ V w ∧
        V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀ ∧ w ∈ G} ≤
      crossRHS ν B a β θ I c u₁ s η ω₀ lam lam' Is₁ Is₂
        ((2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 + 4) * F.rqVar ν)
        ((2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, a i ^ 2 + 4) * F.rqVar ν) := by
  have h := colCross_rq ν weights a β θ hθ0 I hc hu₁ hs hη hω hlam hlam' hS₁ hS₂ hdampT hθa ha hτ
    Is₁ Is₂ hI₁ hI₂ G hG V mV hV0 F.ψ F.φ hF.ψm hF.φm hF.ψ0 hF.ψi hF.φi hF.φ2 hU
  refine h.trans ?_
  exact crossRHS_mono ν B a β θ I c u₁ s η ω₀ lam lam' Is₁ Is₂
    (RQ.rqMean_le ν hF hB a θ I) (RQ.rqMean_le ν hF hB a θ Iᶜ)

/-- **Summed column crossing (hX-type bound).** -/
theorem sumCross_rqVar (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    (x : Rows n p) (T : Finset (Fin p)) (β : Vec n) (θ : ℝ) (hθ0 : 0 ≤ θ) (I : Fin p → Finset (Fin n))
    {c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ} (hc : 0 < c) (hu₁ : 0 < u₁) (hs : 0 < s) (hη : 0 < η)
    (hω : 0 ≤ ω₀) (hlam : 0 ≤ lam) (hlam' : 0 ≤ lam')
    (hD : ∀ j ∈ T, 0 < ∑ i, dev x i j ^ 2)
    (hS₁ : ∀ j ∈ T, 0 < ∑ i, onI (I j) (colA x j) i ^ 2)
    (hS₂ : ∀ j ∈ T, 0 < ∑ i, onI (I j)ᶜ (colA x j) i ^ 2)
    (hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))))
    (hθa : ∀ j ∈ T, ∀ i, |θ * colA x j i| ≤ T₀) (ha : ∀ j ∈ T, ∀ i, Ξ ^ 2 * colA x j i ^ 2 ≤ u₁ ^ 2)
    (hτ : ∀ j ∈ T, ∀ i, |θ * colA x j i| * B ≤ 1)
    (Is₁ Is₂ : Fin p → Finset (Fin n))
    (hI₁ : ∀ j ∈ T, ((Is₁ j).card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI (I j) (colA x j) i ^ 2)
    (hI₂ : ∀ j ∈ T, ((Is₂ j).card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI (I j)ᶜ (colA x j) i ^ 2)
    (G : Set (Vec n)) (hG : MeasurableSet G) (V : Vec n → ℝ) (mV : Measurable V)
    (hV0 : ∀ w, 0 ≤ V w) (F : RQ n) (hF : F.Good ν)
    (hU : ∀ w ∈ G, 2 * V w ≤ F.eval w) :
    ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum 0 β w - s| ≤ V w ∧
        V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀} ≤
      ∑ j ∈ T, (crossRHS ν B (colA x j) β θ (I j) c u₁ s η ω₀ lam lam' (Is₁ j) (Is₂ j)
        ((2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, colA x j i ^ 2 + 4) *
          F.rqVar ν)
        ((2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, colA x j i ^ 2 + 4) *
          F.rqVar ν) + (sample ν n).real Gᶜ) := by
  refine sum_le_sum fun j hj => ?_
  have hsub : {w | |column (resample x w) j + liftSum 0 β w - s| ≤ V w ∧
      V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀} ⊆
      {w | |linW (colA x j) w / Real.sqrt (1 + quadQ (colA x j) w) + liftSum 0 β w - s| ≤ V w ∧
        V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀ ∧ w ∈ G} ∪ Gᶜ := by
    intro w ⟨h1, h2, h3⟩
    by_cases hw : w ∈ G
    · left
      have e := column_eq_lin x w j (hD j hj)
      rw [e] at h1
      exact ⟨h1, h2, h3, hw⟩
    · exact Or.inr hw
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add ?_ le_rfl))
  exact colCross_rqVar ν weights hB (colA x j) β θ hθ0 (I j) hc hu₁ hs hη hω hlam hlam' (hS₁ j hj)
    (hS₂ j hj) hdampT (hθa j hj) (ha j hj) (hτ j hj) (Is₁ j) (Is₂ j) (hI₁ j hj) (hI₂ j hj)
    G hG V mV hV0 F hF hU

end Section811
end OrdinaryWildThreeHalves
