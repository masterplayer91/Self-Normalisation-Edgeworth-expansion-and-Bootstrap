import SelfNormalized.Section823RunLocal
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (matching)
open SelfNormalized.WildFitted (cubicPhase cubic_uniform_gap)
set_option maxHeartbeats 1200000
variable {n p : ℕ} {ν : ProbabilityMeasure ℝ}

/-- Absolute continuity follows directly from the beta integral's
affine pushforward. In particular the endpoint singularity of the
beta kernel creates no exceptional atoms. -/
theorem runOne_density : (runOneLaw : Measure ℝ) ≪ volume := by
  let μ := (volume.restrict (Ioc (0:ℝ) 1)).withDensity
    (fun x => ENNReal.ofReal (betaKernel (1/2) (3/2) x))
  let m := ENNReal.ofReal (1/betaMass (1/2) (3/2))
  change m • μ.map (fun x : ℝ => 4*x - 1) ≪ volume
  have ac : μ ≪ volume := (withDensity_absolutelyContinuous _ _).trans
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self)
  have aff : Measure.QuasiMeasurePreserving (fun x : ℝ => 4*x - 1) volume volume := by
    simpa only [Function.comp_def, smul_eq_mul, sub_eq_add_neg] using
      (quasiMeasurePreserving_add_right volume (-1:ℝ)).comp
        (Measure.quasiMeasurePreserving_smul volume (by norm_num : (4:ℝ) ≠ 0))
  exact ((ac.map aff.measurable).trans aff.absolutelyContinuous).smul_left m

/-- The second law is a sum of two weighted interval restrictions. -/
theorem runTwo_density : (runTwoLaw : Measure ℝ) ≪ volume := by
  let c := √6
  change ENNReal.ofReal ((c+2)/(2*c^2)) • volume.restrict (Ioc (1-c) 1) +
    ENNReal.ofReal ((c-2)/(2*c^2)) • volume.restrict (Ioc (1:ℝ) (1+c)) ≪ volume
  exact ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _).add_left
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _)

/-- Both implemented probability measures meet the matching multiplier
hypotheses with the same support bound. -/
theorem run_matching (law : ν = runOneLaw ∨ ν = runTwoLaw) : matching ν 4 := by
  rcases law with rfl | rfl
  · refine ⟨runOne_density,supported.1,?_,second_moments.1,?_⟩
    · rw [first_expectation _ (by fun_prop)]
      simpa only [pow_one] using runOneMoments.2.1
    · rw [first_expectation _ (by fun_prop)]
      exact runOneMoments.2.2.2.1
  · refine ⟨runTwo_density,supported.2,?_,second_moments.2,?_⟩
    · rw [second_expectation _ (by fun_prop)]
      simpa only [pow_one] using runTwoMoments.2.1
    · rw [second_expectation _ (by fun_prop)]
      exact runTwoMoments.2.2.2.1

/-- A common quadratic deficit over all frequencies, including those
arbitrarily far from the origin, for both actual multiplier laws. -/
theorem both_runs_damping :
    ∃ c : ℝ, 0 < c ∧ ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
    ∀ s t : ℝ, ‖phi (ν : Measure ℝ) (fun w => s*w + t*w^2)‖ ≤
      exp (-c * min 1 (s^2+t^2)) := by
  obtain ⟨δ₁,p₁,h₁⟩ := cubic_uniform_gap _ runOne_density
  obtain ⟨δ₂,p₂,h₂⟩ := cubic_uniform_gap _ runTwo_density
  let δ := min δ₁ δ₂
  have dp : 0 < δ := lt_min p₁ p₂
  refine ⟨δ/2,by positivity,?_⟩
  intro ν law s t
  let z := ‖phi (ν : Measure ℝ) (fun w => s*w + t*w^2)‖
  have e : δ*min 1 (s^2+t^2) ≤ 1 - z^2 := by
    have nn : 0 ≤ min 1 (s^2+t^2) := by positivity
    unfold z
    have eq : cubicPhase s t 0 = (fun w => s*w + t*w^2) := by funext w; simp [cubicPhase]
    rcases law with rfl | rfl
    · refine (mul_le_mul_of_nonneg_right (min_le_left _ _) nn).trans ?_
      simpa only [eq, zero_pow (by decide : 2 ≠ 0), add_zero] using h₁ s t 0
    · refine (mul_le_mul_of_nonneg_right (min_le_right _ _) nn).trans ?_
      simpa only [eq, zero_pow (by decide : 2 ≠ 0), add_zero] using h₂ s t 0
  refine le_trans ?_ (Real.add_one_le_exp _)
  change z ≤ _
  linarith only [e, sq_nonneg (1-z)]

#print axioms both_runs_damping

end SelfNormalized.TwoRunBounds
end
