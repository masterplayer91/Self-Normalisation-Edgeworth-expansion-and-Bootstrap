import SelfNormalized.Section823RunHeat
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

open Filter
open scoped Topology
namespace Heat
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*} [Fintype ι]

/-- The two fourth moments here are actual integrals, including for
the nonsymmetric beta multiplier. -/
theorem runPair_moment {ν : ProbabilityMeasure ℝ} {r : ℝ} (law : runPair ν r) :
    (∫ w : ℝ, w^4 ∂(ν : Measure ℝ)) = r := by
  rcases law with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rw [first_expectation _ (by fun_prop)]
    exact SelfNormalized.WildWeights.runOneMoments.2.2.2.2.1
  · rw [second_expectation _ (by fun_prop)]
    exact SelfNormalized.WildWeights.runTwoMoments.2.2.2.2.1

theorem wild_affine (H : Jet E) (e : ι → E) (M₄ : ι → ι → ℝ) (common r : ℝ) :
    wildCoefficient H e M₄ common r = wildCoefficient H e M₄ common 0 +
      r * (wildCoefficient H e M₄ common 1 - wildCoefficient H e M₄ common 0) := by
  unfold wildCoefficient
  rw [add_sub_add_left_eq_sub, add_assoc]
  simp only [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold wildTerm
  ring

/-- Extending the wild fourth moment to the formal value one recovers
the iid coefficient, even when the raw input tensors do not arise from
a centered law. -/
theorem wild_at_one (F : E × E → ℝ) (C : E) (a : ℝ)
    (smooth : ContDiffAt ℝ 2 F (C,C)) (level : ∀ᶠ T in 𝓝 C, F (T,T) = a)
    (e : ι → E) (M₄ : ι → ι → ℝ) (M₂ : ι → ℝ) (common : ℝ) :
    let H := fderiv ℝ (fderiv ℝ F) (C,C)
    wildCoefficient H e M₄ common 1 = iidCoefficient H e M₄ M₂ common := by
  dsimp only
  rw [coefficient_identity F C a smooth level, wild_affine _ _ _ _ 3, wild_affine _ _ _ _ (21/5)]
  ring

/-- Replace two CDF expansions using the actual laws' fourth moments by
the iid-coefficient approximation to the same-design affine cutoff.
The common matching-skewness term and both Hessians may vary with level. -/
theorem cutoff_at_iid [NeZero p] (x : Rows n p) {A B η a w : ℝ}
    (ep : 0 < η) (eu : η < 1/2) (cent : a ∈ Icc η (1-η))
    (an : 0 ≤ A) (bn : 0 ≤ B) (wp : 0 < w) (sm : w ≤ fitRadius η A B)
    (F : ℝ → E × E → ℝ) (C : E) (e : ι → E)
    (M₄ : ι → ι → ℝ) (M₂ : ι → ℝ) (common : ℝ → ℝ)
    (smooth : ContDiffAt ℝ 2 (F a) (C,C)) (level : ∀ᶠ T in 𝓝 C, F a (T,T) = a)
    (fit : ∀ ν : ProbabilityMeasure ℝ, ν = runOneLaw ∨ ν = runTwoLaw →
      let r := ∫ u : ℝ, u^4 ∂(ν : Measure ℝ)
      let h := fun b => wildCoefficient (fderiv ℝ (fderiv ℝ (F b)) (C,C)) e M₄ (common b) r / n
      |h a| ≤ A*√w ∧
      (∀ b ∈ Icc (η/2) (1-η/2), |h b - h a| ≤ A*√w*|b-a|) ∧
      (∀ b ∈ Icc (η/2) (1-η/2), |fittedRankCDF ν x b - (b + h b)| ≤ B*w)) :
    |(8*runQuantile runOneLaw x a - 5*runQuantile runTwoLaw x a)/3 -
        (a - iidCoefficient (fderiv ℝ (fderiv ℝ (F a)) (C,C)) e M₄ M₂ (common a) / n)| ≤
      cutoffCost A B*w := by
  let W := fun b => wildCoefficient (fderiv ℝ (fderiv ℝ (F b)) (C,C)) e M₄ (common b)
  let h₀ := fun b => W b 0 / n
  let h₁ := fun b => (W b 1 - W b 0) / n
  have rep (r : ℝ) : (fun b => W b r / n) = fun b => h₀ b + r * h₁ b := by
    funext b
    unfold h₀ h₁ W
    rw [wild_affine _ _ _ _ r]
    ring
  have runs : RankExpansion x η a w A B h₀ h₁ := by
    intro ν r hr
    have u := fit ν (hr.elim (fun g => Or.inl g.1) (fun g => Or.inr g.1))
    rw [runPair_moment hr] at u
    rw [← rep r]
    exact u
  have eq : h₀ a + h₁ a =
      iidCoefficient (fderiv ℝ (fderiv ℝ (F a)) (C,C)) e M₄ M₂ (common a) / n := by
    rw [← wild_at_one (F a) C a smooth level e M₄ M₂]
    unfold h₀ h₁ W
    ring
  rw [← eq]
  exact run_cutoff_of_cdfs x h₀ h₁ ep eu cent an bn wp sm runs

#print axioms cutoff_at_iid

end Heat
end SelfNormalized.TwoRunBounds
end
