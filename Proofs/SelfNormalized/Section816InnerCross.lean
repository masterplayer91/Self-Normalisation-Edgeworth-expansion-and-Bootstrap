/-
  The same two halves certify all row-quadratic widths. The statement is
  about the original parent. Only the proof of the crossing bound evaluates
  the unmarked columns on the bounded parent.
-/
import SelfNormalized.Section816InnerGate
import SelfNormalized.Section816InnerEnergy

open Real MeasureTheory Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n m : ℕ} [NeZero n] {ν : ProbabilityMeasure ℝ}
  {P : ProbabilityMeasure (Vec (m + 1))} {B C h M κ K M₆ : ℝ}
  (R : InnerCuts ν B C h) {x : Rows n (m + 1)}

theorem InnerCuts.crossing_data (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n (m + 1) ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {s L : ℝ} (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n (m + 1))) (hL : 0 ≤ L)
    (T : Finset (Fin (m + 1))) :
    ∃ I : Fin (m + 1) → Finset (Fin n),
      ∃ X : CrossData ν B (R.parent x) T s I R.c R.u R.T₀ (R.u / Real.sqrt (R.leverage n (m + 1)))
          s (1 / s ^ 2) (1 / s) (L * s ^ 2) (2 * L),
        X.Is₁ = (fun _ => energyIndices n (R.leverage n (m + 1))) ∧ X.Is₂ = X.Is₁ := by
  have hD : ∀ j ∈ T, 0 < ∑ i, dev (R.parent x) i j ^ 2 :=
    fun j _ => (R.column data hs hx j).2.1
  have hm : ∀ j ∈ T, ∀ i, colA (R.parent x) j i ^ 2 ≤ R.leverage n (m + 1) :=
    fun j _ => (R.column data hs hx j).2.2
  have hU := R.leverage_pos n (m + 1)
  have hV : R.leverage n (m + 1) ≤ 16 * B ^ 2 * R.leverage n (m + 1) :=
    le_mul_of_one_le_left hU.le (by nlinarith [R.hB])
  obtain ⟨hM4, ht, hτ, -⟩ := innerCap_levels R.hB R.hC R.hT (logSize_ge_one n (m + 1))
    (R.leverage_eq n (m + 1)).le hU.le hV hp hu
  obtain ⟨I, hI⟩ := column_halves hD hM4 hm
  exact ⟨I, CrossData.ofEnergy (zero_le_one.trans R.hB) R.hc R.hu hp hL R.damp
    hU ht hτ hD hm hI, rfl, rfl⟩

/-- Both width bounds on the original sample follow by applying the final
universal quantifier twice, with a common split, tilt and damping exponent. -/
theorem InnerCuts.crossings (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n (m + 1) ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {s L : ℝ} (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n (m + 1))) (hL : 0 ≤ L)
    {T : Finset (Fin (m + 1))} (hT : T ⊆ unmarkedSel R.cutoff x) :
    ∃ I : Fin (m + 1) → Finset (Fin n),
      ∀ (β : Vec n) (G : Set (Vec n)), MeasurableSet G →
      ∀ (V : Vec n → ℝ), Measurable V → (∀ w, 0 ≤ V w) →
      ∀ (F : RQ n), F.Good ν → (∀ w ∈ G, 2 * V w ≤ F.eval w) →
      ∑ j ∈ T, (sample ν n).real {w | |OrdinaryWildThreeHalves.column (resample x w) j +
          liftSum 0 β w - s| ≤ V w ∧ V w ≤ 1 / s ∧ |liftSum 0 β w| ≤ 1 / s} ≤
        crossSum ν B (R.parent x) T β s I R.c R.u s (1 / s ^ 2) (1 / s) (L * s ^ 2) (2 * L)
          (fun _ => energyIndices n (R.leverage n (m + 1)))
          (fun _ => energyIndices n (R.leverage n (m + 1))) (F.rqVar ν) ((sample ν n).real Gᶜ) := by
  obtain ⟨I, X, h₁, h₂⟩ := R.crossing_data data hs hx hp hu hL T
  refine ⟨I, fun β G hG V mV hV F hF hU => ?_⟩
  rw [(R.agree x).cross_sum ν (fun w => liftSum 0 β w) V s (1 / s) hT]
  have hc := crossSum_of R.weights.1 (zero_le_one.trans R.hB) X β G hG V mV hV F hF hU
  rwa [h₂, h₁] at hc

end Section811
end OrdinaryWildThreeHalves
