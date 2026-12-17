/-
  The good-weight condition is used once for the maximum, before the union
  over columns. The row-quadratic majorant alone needs to be measurable.
  In particular there is no factor p on the failure probability of the
  weight event and no need for estimates on the widths outside that event.
-/
import SelfNormalized.Section816InnerCross
import SelfNormalized.Section814RQSample
import SelfNormalized.Section814InnerHalf

open Real MeasureTheory Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n m : ℕ} {ν : ProbabilityMeasure ℝ} {B C h : ℝ}

theorem RQ.Good.nonneg_eval {F : RQ n} (hF : F.Good ν) (w : Vec n) : 0 ≤ F.eval w :=
  add_nonneg (sum_nonneg fun i _ => hF.ψ0 i (w i)) (sum_nonneg fun _ _ => sq_nonneg _)

theorem RQ.Good.measurable_eval {F : RQ n} (hF : F.Good ν) : Measurable F.eval := by
  unfold eval rqFull
  exact (Finset.measurable_sum _ fun i _ => (hF.ψm i).comp (measurable_pi_apply i)).add
    (Finset.measurable_sum _ fun k _ => (Finset.measurable_sum _ fun i _ =>
      (hF.φm k i).comp (measurable_pi_apply i)).pow_const 2)

theorem liftSum_variance (hw : weightClass ν B) (β : Vec n) :
    (sqRQ (lsRow β)).rqVar ν =
      (∫ y, (y ^ 2 - 1) ^ 2 ∂(ν : Measure ℝ)) * ∑ i, β i ^ 2 := by
  have he : ∀ i, (∫ y, lsRow β i y ∂(ν : Measure ℝ)) = 0 := by
    intro i
    unfold lsRow
    rw [integral_const_mul, integral_sub (weight_pow_integrable hw 2) (integrable_const _),
      hw.2.1]
    simp
  have he₂ : ∀ i, (∫ y, lsRow β i y ^ 2 ∂(ν : Measure ℝ)) =
      (∫ y, (y ^ 2 - 1) ^ 2 ∂(ν : Measure ℝ)) * β i ^ 2 := by
    intro i
    simp only [lsRow, mul_pow, integral_const_mul]
    ring
  simp [sqRQ, RQ.rqVar, RQ.mk', he, he₂, Finset.mul_sum]

theorem liftSum_price (hw : weightClass ν B) (β : Vec n) {ω : ℝ} (hω : 0 < ω) :
    (sample ν n).real {w | ω < |liftSum 0 β w|} ≤
      (∫ y, (y ^ 2 - 1) ^ 2 ∂(ν : Measure ℝ)) * (∑ i, β i ^ 2) / ω ^ 2 := by
  have hF := sqRQ_good hw (lsRow β) (fun i => by unfold lsRow; fun_prop)
  have hsub : {w | ω < |liftSum 0 β w|} ⊆ {w | ω ^ 2 < (sqRQ (lsRow β)).eval w} := by
    intro w hw'
    simp only [Set.mem_setOf_eq] at hw' ⊢
    rw [sqRQ_eval, ← liftSum_zero_rows, ← sq_abs (liftSum 0 β w)]
    exact pow_lt_pow_left₀ hw' hω.le (by norm_num)
  rw [← liftSum_variance hw]
  exact (measureReal_mono hsub).trans
    ((markov_real _ _ hF.nonneg_eval (RQ.eval_integrable hF) (by positivity)).trans
      (div_le_div_of_nonneg_right (RQ.integral_le hF) (sq_nonneg _)))

variable (R : InnerCuts ν B C h)

/-- The contribution from unmarked columns uses the unconditional
row-quadratic width. Marked columns are left as one maximum event. -/
def InnerCuts.crossPrice (x : Rows n (m + 1)) (s L : ℝ) (β : Vec n)
    (I : Fin (m + 1) → Finset (Fin n)) (W : RQ n) (bad : Set (Vec n)) : ℝ :=
  (sample ν n).real bad + (W.rqVar ν / 2 / (1 / s) +
    ((∫ y, (y ^ 2 - 1) ^ 2 ∂(ν : Measure ℝ)) * (∑ i, β i ^ 2) / (1 / s) ^ 2) +
    crossSum ν B (R.parent x) (unmarkedSel R.cutoff x) β s I R.c R.u s (1 / s ^ 2) (1 / s)
      (L * s ^ 2) (2 * L) (fun _ => energyIndices n (R.leverage n (m + 1)))
      (fun _ => energyIndices n (R.leverage n (m + 1))) (W.rqVar ν) 0 +
    (sample ν n).real {w | ∃ j ∉ unmarkedSel R.cutoff x, s - 2 * (1 / s) ≤
      OrdinaryWildThreeHalves.column (resample x w) j})

theorem InnerCuts.crossPrice_bound [NeZero n] {P : ProbabilityMeasure (Vec (m + 1))}
    {M κ K M₆ : ℝ} {x : Rows n (m + 1)} (data : dataClass6 P M κ K M₆)
    (hs : R.threshold M M₆ * logSize n (m + 1) ≤ (n : ℝ)) (hx : x ∈ R.gate n P)
    {s L : ℝ} (hp : 0 < s) (hu : s ≤ C * Real.sqrt (logSize n (m + 1))) (hL : 0 ≤ L) :
    ∃ I : Fin (m + 1) → Finset (Fin n), ∀ (β : Vec n) (W : RQ n), W.Good ν →
      ∀ (bad : Set (Vec n)) (V : Vec n → ℝ), (∀ w ∉ bad, 2 * V w ≤ W.eval w) →
        (sample ν n).real {w | |score (resample x w) + liftSum 0 β w - s| ≤ V w} ≤
          R.crossPrice x s L β I W bad := by
  obtain ⟨I, hI⟩ := R.crossings data hs hx hp hu hL
    (T := unmarkedSel R.cutoff x) (fun _ hx => hx)
  refine ⟨I, fun β W hW bad V hV => ?_⟩
  have hω : 0 < 1 / s := by positivity
  let U := fun w => W.eval w / 2
  have hsub : {w | |score (resample x w) + liftSum 0 β w - s| ≤ V w} ⊆
      bad ∪ {w | |score (resample x w) + liftSum 0 β w - s| ≤ U w} := by
    intro w hw
    by_cases hb : w ∈ bad
    · exact Or.inl hb
    · exact Or.inr (le_trans hw (show V w ≤ U w from by unfold U; linarith [hV w hb]))
  have hU : ∀ w, 0 ≤ U w := fun w => div_nonneg (hW.nonneg_eval w) (by norm_num)
  have htail : (sample ν n).real {w | 1 / s < U w} ≤ W.rqVar ν / 2 / (1 / s) := by
    refine (markov_real _ _ hU ((RQ.eval_integrable hW).div_const 2) hω).trans ?_
    unfold U
    rw [integral_div]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (RQ.integral_le hW)
      (by norm_num)) hω.le
  have hc := hI β Set.univ MeasurableSet.univ U (hW.measurable_eval.div_const 2) hU W hW
    (fun w _ => by unfold U; linarith)
  rw [Set.compl_univ, measureReal_empty] at hc
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add le_rfl ?_))
  exact (maxCross_le _ x (unmarkedSel R.cutoff x) (liftSum 0 β) U s (1 / s)).trans
    (add_le_add (add_le_add (add_le_add htail (liftSum_price R.weights.1 β hω)) hc) le_rfl)

end Section811
end OrdinaryWildThreeHalves
