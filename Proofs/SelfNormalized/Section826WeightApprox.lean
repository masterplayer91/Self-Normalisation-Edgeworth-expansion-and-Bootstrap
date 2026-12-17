import SelfNormalized.Section826WeightBridge
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound)

variable [NeZero p] {c U D J A B b ρ M η : ℝ}


variable {T K C : ℝ}

/-- The lower and upper numerator integrals may err by T/n² on the
scatter box. The overshoot allowance J remains in force elsewhere. -/
def ApproxProfileBrackets (m k : ℕ) (H D J B T : ℝ) (x : Rows n p) (ν : ProbabilityMeasure ℝ)
    (b v : ℝ) : Prop :=
  ∃ g f : RankPlane p → ℂ, SmoothBand m k n H g ∧ SmoothBand m k n H f ∧
    v - B * sixthWidth x ≤ prediction volume (scatterWeight m n g) ν x ∧
    prediction volume (scatterWeight m n f) ν x ≤ v + B * sixthWidth x ∧
    (∀ z : RankPlane p, (∀ j l, |z.2 (quadraticSlot j l)| < D) →
      (bandTrial m n g z).re ≤ (movingCube x b).indicator (fun _ => (1:ℝ)) z + T/(n:ℝ)^2 ∧
      (movingCube x b).indicator (fun _ => (1:ℝ)) z ≤ (bandTrial m n f z).re + T/(n:ℝ)^2) ∧
    (∀ z : RankPlane p, (∃ j l, D ≤ |z.2 (quadraticSlot j l)|) →
      (bandTrial m n g z).re ≤ J ∧ 1 ≤ (bandTrial m n f z).re + J)

def ApproxProfileFit (m k : ℕ) (H D J A B T : ℝ) (x : Rows n p) (η a : ℝ) (h₀ h₁ : ℝ → ℝ) : Prop :=
  ∀ (ν : ProbabilityMeasure ℝ) (r : ℝ), runPair ν r →
    let h := fun t => h₀ t + r * h₁ t
    |h a| ≤ A * tensorScale x ∧
    (∀ b ∈ Icc (η/2) (1-η/2), |h b-h a| ≤ A * tensorScale x * |b-a|) ∧
    ∀ b ∈ Icc (η/2) (1-η/2), ApproxProfileBrackets m k H D J B T x ν b (b+h b)


theorem approx_profile_cdf [NeZero n] {x : Rows n p} {ν : ProbabilityMeasure ℝ} {v : ℝ}
    (kn : 0 ≤ K) (dp : 0 < D) (jn : 0 ≤ J) (tn : 0 ≤ T)
    (size : ∑ i, normalizedSize x i^2 ≤ K)
    (reg : thirdRegular c C U (m * firstOrder p k) x)
    (wt : ∀ f : RankPlane p → ℂ, SmoothBand m k n H f →
      spectralWeight volume c (m * firstOrder p k) n U (scatterWeight m n f))
    (law : ν = runOneLaw ∨ ν = runTwoLaw) (bp : 0 < b) (bu : b < 1)
    (prof : ApproxProfileBrackets m k H D J B T x ν b v) :
    |fittedRankCDF ν x b - v| ≤ (B+T+C+J*scatterCost p K D) * sixthWidth x := by
  classical
  obtain ⟨g,f,hg,hf,lo,hi,inside,outside⟩ := prof
  let ε := T/(n:ℝ)^2
  have nn : 0 ≤ ε := by unfold ε; positivity
  let Q := runWeights ν n
  let l := trial volume (scatterWeight m n g) x
  let u := trial volume (scatterWeight m n f) x
  let L := prediction volume (scatterWeight m n g) ν x
  let R := prediction volume (scatterWeight m n f) ν x
  let E := {w | rawRank (weighted x w) ≤ b}
  let S := scatterBad x D
  have mm : MeasurableSet E := measurableSet_le (raw_rank_measurable.comp
    (show Measurable (weighted x) by unfold weighted; fun_prop)) measurable_const
  obtain ⟨li,le⟩ := conditional_trial reg law (wt g hg)
  obtain ⟨ui,ue⟩ := conditional_trial reg law (wt f hf)
  have ci : Integrable (fun _ => ε) Q := integrable_const _
  have le' : |(∫ w, l w - ε ∂Q) - (L - ε)| ≤ C * sixthWidth x := by
    rw [integral_sub li ci, integral_const, measureReal_univ_eq_one, one_smul, sub_sub_sub_cancel_right]
    exact le
  have ue' : |(∫ w, u w + ε ∂Q) - (R + ε)| ≤ C * sixthWidth x := by
    rw [integral_add ui ci, integral_const, measureReal_univ_eq_one, one_smul, add_sub_add_right_eq_sub]
    exact ue
  have test (w) :
      l w - ε ≤ E.indicator (fun _ => (1:ℝ)) w + S.indicator (fun _ => J) w ∧
      E.indicator (fun _ => (1:ℝ)) w ≤ u w + ε + S.indicator (fun _ => J) w := by
    let z := observedPlane x w
    have xl : l w = (bandTrial m n g z).re :=
      congrArg Complex.re (scatter_synthesis hg (weight_int (wt g hg)) z)
    have xu : u w = (bandTrial m n f z).re :=
      congrArg Complex.re (scatter_synthesis hf (weight_int (wt f hf)) z)
    rw [xl, xu]
    by_cases bad : w ∈ S
    · obtain ⟨l₁,u₁⟩ := outside z ((scatterBad_iff_plane x w D).mp bad)
      rw [indicator_of_mem bad]
      by_cases ev : w ∈ E
      · rw [indicator_of_mem ev]
        constructor <;> linarith only [nn,l₁,u₁]
      rw [indicator_of_not_mem ev]
      constructor <;> linarith only [nn,l₁,u₁]
    have little : ∀ j l, |z.2 (quadraticSlot j l)| < D :=
      fun j l => lt_of_not_ge fun h => bad ((scatterBad_iff_plane x w D).mpr ⟨j,l,h⟩)
    have hit : w ∈ E ↔ z ∈ movingCube x b := rawRank_le_iff_movingCube x w bp bu
    have eq : E.indicator (fun _ => (1:ℝ)) w = (movingCube x b).indicator (fun _ => (1:ℝ)) z := by
      by_cases ev : w ∈ E
      · rw [indicator_of_mem ev, indicator_of_mem (hit.mp ev)]
      rw [indicator_of_not_mem ev, indicator_of_not_mem (mt hit.mpr ev)]
    rw [eq, indicator_of_not_mem bad, add_zero, add_zero]
    exact ⟨sub_le_iff_le_add.mpr (inside z little).1, (inside z little).2⟩
  have cost : ε ≤ T * sixthWidth x := by
    unfold ε sixthWidth
    rw [mul_add, ← mul_div_assoc, mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have low : v - (B+T)*sixthWidth x ≤ L-ε := by unfold L; linarith only [lo,cost]
  have high : R+ε ≤ v + (B+T)*sixthWidth x := by unfold R; linarith only [hi,cost]
  refine (trial_bracket mm (li.sub ci) (ui.add ci) jn le' ue' test low high).trans ?_
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (conditional_scatter x kn dp size law) jn)).trans_eq
    (by ring)

theorem approx_profile_to_rank [NeZero n] (ep : 0 < η) {x : Rows n p} {h₀ h₁ : ℝ → ℝ}
    (kn : 0 ≤ K) (dp : 0 < D) (jn : 0 ≤ J) (an : 0 ≤ A) (tn : 0 ≤ T)
    (size : ∑ i, normalizedSize x i^2 ≤ K)
    (reg : thirdRegular c C U (m * firstOrder p k) x)
    (wt : ∀ f : RankPlane p → ℂ, SmoothBand m k n H f →
      spectralWeight volume c (m * firstOrder p k) n U (scatterWeight m n f))
    (prof : ApproxProfileFit m k H D J A B T x η a h₀ h₁) :
    RankExpansion x η a (sixthWidth x) (A*scaleFactor K)
      (B+T+C+J*scatterCost p K D) h₀ h₁ := by
  intro ν r law
  obtain ⟨l,h,br⟩ := prof ν r law
  have u := mul_le_mul_of_nonneg_left (tensorScale_le x kn size) an
  rw [← mul_assoc] at u
  have laws : ν=runOneLaw ∨ ν=runTwoLaw :=
    law.elim (fun h => .inl h.1) (fun h => .inr h.1)
  refine ⟨l.trans u, fun b hb => (h b hb).trans (mul_le_mul_of_nonneg_right u (abs_nonneg _)), ?_⟩
  intro b hb
  exact approx_profile_cdf kn dp jn tn size reg wt laws (by linarith [hb.1])
    (by linarith [hb.2]) (br b hb)

#print axioms approx_profile_cdf
#print axioms approx_profile_to_rank

end SelfNormalized.TwoRunBounds
end
