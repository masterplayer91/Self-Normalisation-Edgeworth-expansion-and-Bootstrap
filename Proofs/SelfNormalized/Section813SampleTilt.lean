/-
  The product of row tilts is the tilt of the sample by the row sum:
  `sample (rowTilt P g) m = (sample P m).tilted (∑ i, g (x i))`.
  This identifies the per-row tilted laws of Lemma 8.13.2 (`rowTilt`) with the sample tilts
  `τ` used in the crossing bound `central_max_crossing_at_fitted_cut` of Theorem 4.1.
-/
import SelfNormalized.Section813Averaging

noncomputable section

open MeasureTheory Real

namespace OrdinaryWildThreeHalves
namespace Section813

theorem pi_prod_integral_gen {α : Type*} [MeasurableSpace α] {m : ℕ} (μ : Measure α)
    [IsProbabilityMeasure μ] (F : Fin m → α → ℝ) :
    (∫ w, ∏ i, F i (w i) ∂Measure.pi (fun _ : Fin m => μ)) = ∏ i, ∫ y, F i y ∂μ := by
  let ms : ∀ _ : Fin m, MeasureSpace α := fun _ => ⟨μ⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin m) _ (fun _ => α) F ms
    (fun _ => inferInstanceAs (SigmaFinite μ))

theorem sample_rowTilt {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) {L : ℝ}
    (g : α → ℝ) (gm : Measurable g) (cap : ∀ x, |g x| ≤ L) (m : ℕ) :
    sample (rowTilt P g gm cap) m = (sample P m).tilted (fun x => ∑ i, g (x i)) := by
  unfold sample
  apply Measure.pi_eq
  intro s hs
  have hbox : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs
  change ((Measure.pi fun _ : Fin m => (P : Measure α)).tilted fun x => ∑ i, g (x i))
      (Set.univ.pi s) = ∏ i, ((P : Measure α).tilted g) (s i)
  rw [tilted_apply_eq_ofReal_integral' _ hbox]
  simp_rw [tilted_apply_eq_ofReal_integral' _ (hs _)]
  set Z₁ := ∫ y, exp (g y) ∂(P : Measure α)
  have hZ₁ : 0 < Z₁ := integral_exp_pos (by
    refine Integrable.mono' (integrable_const (exp L)) (gm.exp.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
      exact exp_le_exp.mpr ((le_abs_self _).trans (cap y)))
  have hZ : ∫ x, exp (∑ i, g (x i)) ∂Measure.pi (fun _ : Fin m => (P : Measure α)) = Z₁ ^ m := by
    simp_rw [Real.exp_sum]
    rw [pi_prod_integral_gen (P : Measure α) (fun _ y => exp (g y))]
    simp [Z₁]
  rw [hZ]
  have hfac : ∀ i, 0 ≤ ∫ y in s i, exp (g y) / Z₁ ∂(P : Measure α) :=
    fun i => setIntegral_nonneg (hs i) fun y _ => (div_pos (exp_pos _) hZ₁).le
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hfac i)]
  congr 1
  rw [← integral_indicator hbox]
  have hpt : (Set.univ.pi s).indicator (fun x => exp (∑ i, g (x i)) / Z₁ ^ m) =
      fun x => ∏ i, (s i).indicator (fun y => exp (g y) / Z₁) (x i) := by
    funext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      have hx' : ∀ i, x i ∈ s i := fun i => hx i (Set.mem_univ i)
      simp_rw [Set.indicator_of_mem (hx' _)]
      rw [Real.exp_sum, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    · rw [Set.indicator_of_not_mem hx]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hx
      obtain ⟨i, hi⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_not_mem hi _)).symm
  rw [hpt, pi_prod_integral_gen (P : Measure α)]
  exact Finset.prod_congr rfl fun i _ => integral_indicator (hs i)

end Section813
end OrdinaryWildThreeHalves
