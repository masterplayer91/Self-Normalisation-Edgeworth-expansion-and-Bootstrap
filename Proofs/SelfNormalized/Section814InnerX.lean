/-
  The crossing fields `hX₁`, `hX₂` of `InnerFactoryDataH` from row-quadratic widths.
-/
import SelfNormalized.Section814ColTail

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

variable {n m : ℕ}

/-- Crossing data shared by both fields. -/
structure CrossData (ν : ProbabilityMeasure ℝ) (B : ℝ) (x : Rows n (m + 1)) (T : Finset (Fin (m + 1)))
    (θ : ℝ) (I : Fin (m + 1) → Finset (Fin n)) (c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ) where
  hθ0 : 0 ≤ θ
  hc : 0 < c
  hu₁ : 0 < u₁
  hs : 0 < s
  hη : 0 < η
  hω : 0 ≤ ω₀
  hlam : 0 ≤ lam
  hlam' : 0 ≤ lam'
  hD : ∀ j ∈ T, 0 < ∑ i, dev x i j ^ 2
  hS₁ : ∀ j ∈ T, 0 < ∑ i, onI (I j) (colA x j) i ^ 2
  hS₂ : ∀ j ∈ T, 0 < ∑ i, onI (I j)ᶜ (colA x j) i ^ 2
  hdampT : ∀ t, |t| ≤ T₀ → ∀ u v : ℝ,
    ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2)))
  hθa : ∀ j ∈ T, ∀ i, |θ * colA x j i| ≤ T₀
  ha : ∀ j ∈ T, ∀ i, Ξ ^ 2 * colA x j i ^ 2 ≤ u₁ ^ 2
  hτ : ∀ j ∈ T, ∀ i, |θ * colA x j i| * B ≤ 1
  Is₁ : Fin (m + 1) → Finset (Fin n)
  Is₂ : Fin (m + 1) → Finset (Fin n)
  hI₁ : ∀ j ∈ T, ((Is₁ j).card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI (I j) (colA x j) i ^ 2
  hI₂ : ∀ j ∈ T, ((Is₂ j).card : ℝ) * u₁ ^ 2 ≤ Ξ ^ 2 * ∑ i, onI (I j)ᶜ (colA x j) i ^ 2

/-- The summed crossing bound for a width with size `R` (= `rqVar`). -/
def crossSum (ν : ProbabilityMeasure ℝ) (B : ℝ) (x : Rows n (m + 1)) (T : Finset (Fin (m + 1)))
    (β : Vec n) (θ : ℝ) (I : Fin (m + 1) → Finset (Fin n)) (c u₁ s η ω₀ lam lam' : ℝ)
    (Is₁ Is₂ : Fin (m + 1) → Finset (Fin n)) (R PG : ℝ) : ℝ :=
  ∑ j ∈ T, (crossRHS ν B (colA x j) β θ (I j) c u₁ s η ω₀ lam lam' (Is₁ j) (Is₂ j)
    ((2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, colA x j i ^ 2 + 4) * R)
    ((2 * Real.exp 2 + 16 * Real.exp 2 ^ 2 * B ^ 2 * θ ^ 2 * ∑ i, colA x j i ^ 2 + 4) * R) + PG)

theorem crossSum_of {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    {x : Rows n (m + 1)} {T : Finset (Fin (m + 1))} {θ : ℝ} {I : Fin (m + 1) → Finset (Fin n)}
    {c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ} (X : CrossData ν B x T θ I c u₁ T₀ Ξ s η ω₀ lam lam')
    (β : Vec n) (G : Set (Vec n)) (hG : MeasurableSet G) (V : Vec n → ℝ) (mV : Measurable V)
    (hV0 : ∀ w, 0 ≤ V w) (F : RQ n) (hF : F.Good ν) (hU : ∀ w ∈ G, 2 * V w ≤ F.eval w) :
    ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum 0 β w - s| ≤ V w ∧
        V w ≤ ω₀ ∧ |liftSum 0 β w| ≤ ω₀} ≤
      crossSum ν B x T β θ I c u₁ s η ω₀ lam lam' X.Is₁ X.Is₂ (F.rqVar ν) ((sample ν n).real Gᶜ) :=
  sumCross_rqVar ν weights hB x T β θ X.hθ0 I X.hc X.hu₁ X.hs X.hη X.hω X.hlam X.hlam' X.hD X.hS₁
    X.hS₂ X.hdampT X.hθa X.ha X.hτ X.Is₁ X.Is₂ X.hI₁ X.hI₂ G hG V mV hV0 F hF hU

/-- **`hX₁` from widths of `IL`, `XD`, `E₂`.** -/
theorem hX₁_of_rq {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {t : ℝ} {k : ℕ}
    {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam₀ : ℝ}
    {c₀' : Rows n (m + 1) → Finset (Fin (m + 1))} {κE κH : ℝ} {bad : Set (Vec n)} {Rs c₀ : ℝ}
    (F : RetainedFactoryG ν d x t k A B₀ κX κY lam₀ c₀' κE κH bad Rs c₀)
    {T : Finset (Fin (m + 1))} {θ : ℝ} {I : Fin (m + 1) → Finset (Fin n)} {c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ}
    (X : CrossData ν F.B x T θ I c u₁ T₀ Ξ s η ω₀ lam lam')
    (h₀ f₀ : ℝ) (hf : 0 < f₀) (β : Vec n) (E₂ : Vec n → ℝ) {ε CXD : ℝ} (hε : 0 < ε)
    {FIL FXD Fdel FIC : RQ n} {CIC : ℝ} (gIL : FIL.Good ν) (gXD : FXD.Good ν) (gdel : Fdel.Good ν)
    (gIC : FIC.Good ν) (hCIC : 0 ≤ CIC) (hK₀ : 0 ≤ F.K₀) (hR₀ : 0 ≤ F.R₀) (hL₀ : 0 ≤ F.L₀) (hXs : 0 ≤ F.Xs) (hPe : 0 ≤ F.Pe)
    (hCXD : 0 ≤ CXD) (G : Set (Vec n)) (hGm : MeasurableSet G)
    (mE : Measurable (fun w => F.E₁ h₀ f₀ (fun w => liftSum (0 : Vec n) β w) E₂ w))
    (hE0 : ∀ w, 0 ≤ F.E₁ h₀ f₀ (fun w => liftSum (0 : Vec n) β w) E₂ w)
    (hIL : ∀ w ∈ G, F.IL w ≤ FIL.eval w) (hXD : ∀ w ∈ G, F.XD w ≤ CXD + FXD.eval w)
    (hdel : ∀ w ∈ G, E₂ w ≤ Fdel.eval w) (hic : ∀ w ∈ G, F.icw w ^ 2 ≤ CIC + FIC.eval w) :
    ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) β w - s| ≤
        2 * (2 * F.E₁ h₀ f₀ (fun w => liftSum (0 : Vec n) β w) E₂ w / f₀) ∧
        2 * (2 * F.E₁ h₀ f₀ (fun w => liftSum (0 : Vec n) β w) E₂ w / f₀) ≤ ω₀ ∧
        |liftSum (0 : Vec n) β w| ≤ ω₀} ≤
      crossSum ν F.B x T β θ I c u₁ s η ω₀ lam lam' X.Is₁ X.Is₂
        ((E1rq F.Xs F.Pe F.K₀ CIC (|gt lam₀ B₀ t| + F.K₀ * F.R₀) (F.L₀ + F.K₀ * F.ic₀) h₀ f₀ CXD
          β ε FIL FXD Fdel FIC).rqVar ν) ((sample ν n).real Gᶜ) := by
  have hγ : 0 ≤ |gt lam₀ B₀ t| + F.K₀ * F.R₀ := by have := mul_nonneg hK₀ hR₀; positivity
  have ha : 0 ≤ F.L₀ + F.K₀ * F.ic₀ := add_nonneg hL₀ (mul_nonneg hK₀ F.hic₀)
  have h0 : 0 ≤ F.Xs + F.Pe + F.K₀ * CIC + (F.L₀ + F.K₀ * F.ic₀) * |h₀| + CXD := by
    have := mul_nonneg hK₀ hCIC
    have := mul_nonneg ha (abs_nonneg h₀)
    linarith
  exact crossSum_of F.weights F.hB X β G hGm
    (fun w => 2 * (2 * F.E₁ h₀ f₀ (fun w => liftSum (0 : Vec n) β w) E₂ w / f₀))
    (((mE.const_mul 2).div_const f₀).const_mul 2)
    (fun w => by have := hE0 w; positivity) _
    (E1rq_good F.weights β hε gIL gXD gdel gIC hK₀ hf hγ ha h0)
    (fun w hw => E1_le_rq F h₀ f₀ hf β E₂ hε hK₀ hR₀ hL₀ G hIL hXD hdel hic w hw)

/-- **`hX₂` from a width of `E₂`.** -/
theorem hX₂_of_rq {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (hB : 0 ≤ B)
    {x : Rows n (m + 1)} {T : Finset (Fin (m + 1))} {θ : ℝ} {I : Fin (m + 1) → Finset (Fin n)}
    {c u₁ T₀ Ξ s η ω₀ lam lam' : ℝ} (X : CrossData ν B x T θ I c u₁ T₀ Ξ s η ω₀ lam lam')
    (f₀ : ℝ) (hf : 0 < f₀) (β : Vec n) (E₂ : Vec n → ℝ) (mE : Measurable E₂)
    (hE0 : ∀ w, 0 ≤ E₂ w) {Fdel : RQ n} (gdel : Fdel.Good ν) (G : Set (Vec n))
    (hGm : MeasurableSet G) (hdel : ∀ w ∈ G, E₂ w ≤ Fdel.eval w) :
    ∑ j ∈ T, (sample ν n).real {w | |column (resample x w) j + liftSum (0 : Vec n) β w - s| ≤
        2 * (2 * E₂ w / f₀) ∧ 2 * (2 * E₂ w / f₀) ≤ ω₀ ∧ |liftSum (0 : Vec n) β w| ≤ ω₀} ≤
      crossSum ν B x T β θ I c u₁ s η ω₀ lam lam' X.Is₁ X.Is₂
        ((Fdel.smul (8 / f₀)).rqVar ν) ((sample ν n).real Gᶜ) := by
  refine crossSum_of weights hB X β G hGm _ (((mE.const_mul 2).div_const f₀).const_mul 2)
    (fun w => by have := hE0 w; positivity) _ (gdel.smul (by positivity)) (fun w hw => ?_)
  rw [RQ.eval_smul (by positivity)]
  have := hdel w hw
  have e : 2 * (2 * (2 * E₂ w / f₀)) = 8 / f₀ * E₂ w := by ring
  rw [e]
  exact mul_le_mul_of_nonneg_left this (by positivity)

end Section811
end OrdinaryWildThreeHalves
