import SelfNormalized.Section823RunScatter
import SelfNormalized.Section823RunShift
import SelfNormalized.Section823RunFit
import SelfNormalized.Section823RunPairing
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

variable [NeZero p]

/-- Failure of a rank expansion costs at most the scatter exception
and failure of the locally extended CDF calculation on a bounded design. -/
theorem localized_failure [NeZero n] (P : RowLaw p)
    {K d A : ℝ} (kn : 0 ≤ K) (dp : 0 < d) (an : 0 ≤ A) (η a B δ : ℝ)
    (h₀ h₁ : Rows n p → ℝ → ℝ) :
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    Q.real {x | sixthWidth x ≤ δ ∧ ¬ RankExpansion x η a (sixthWidth x)
        (A*scaleFactor K) (B+scatterCost p K d) (h₀ x) (h₁ x)} ≤
      Q.real {x | K ≤ ∑ i, normalizedSize x i ^ 2} +
      Q.real {x | (∑ i, normalizedSize x i ^ 2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬ LocalExpansion x η a d A B (h₀ x) (h₁ x)} := by
  refine le_trans (measureReal_mono ?_) (measureReal_union_le _ _)
  intro x hx
  by_cases big : K ≤ ∑ i, normalizedSize x i ^ 2
  · exact Or.inl big
  have sm := le_of_not_ge big
  exact Or.inr ⟨sm, hx.1, fun fit =>
    hx.2 (rankExpansion_of_local x kn dp an sm (h₀ x) (h₁ x) fit)⟩

/-- Combined reduction with law-dependent finite upper scatter threshold K.
The terms still to be estimated are the local CDF failure probability,
a same-data strip, and the row approximation remainders in the two
population experiments. No conditioning on a continuously distributed
bootstrap statistic is required. -/
theorem two_run_local_bound (P : RowLaw p) (M : ℝ)
    (hm : momentBound P 6 M) {η : ℝ} (ep : 0 < η) (eu : η < 1/2) :
    ∃ K L : ℝ, 0 < K ∧ 0 < L ∧
    ∀ {d A B : ℝ}, 0 < d → 0 ≤ A → 0 ≤ B →
    ∀ n : ℕ, ∀ [NeZero n], ∀ a ∈ Icc η (1-η),
    ∀ (h₀ h₁ : Rows n p → ℝ → ℝ) (k₀ k₄ k₃₃ U E : ℝ),
    let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
    let δ := fitRadius η (A*scaleFactor K) (B+scatterCost p K d)
    let R := cutoffCost (A*scaleFactor K) (B+scatterCost p K d)
    let h := fun x => h₀ x a + h₁ x a
    Measurable h →
    RowApproximation n (Q.real {x | rawRank x ≤ a} - a) k₀ k₄ k₃₃ U E →
    RowApproximation n (rankMove P a h) (-k₀) (-k₄) (-k₃₃) U E →
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a - a| ≤
      ((1+p*M)/δ + L + 3*U + 2*|k₃₃|)/(n:ℝ)^2 + 4*E +
      Q.real {x | (∑ i, normalizedSize x i ^ 2) ≤ K ∧ sixthWidth x ≤ δ ∧
        ¬ LocalExpansion x η a d A B (h₀ x) (h₁ x)} +
      Q.real {x | |rawRank x - (a - h x)| ≤ R * sixthWidth x} := by
  obtain ⟨K,L,kp,lp,high⟩ := size_upper_rate P M hm
  refine ⟨K,L,kp,lp,?_⟩
  intro d A B dp an bn n inst a cent h₀ h₁ k₀ k₄ k₃₃ U E Q δ R h meas raw move
  have size := (localized_failure P kp.le dp an η a B δ h₀ h₁).trans
    (add_le_add (high n) le_rfl)
  have comp := two_run_comparison P M hm ep eu cent
    (mul_nonneg an (scaleFactor_pos kp.le).le)
    (add_nonneg bn (scatterCost_nn p kp.le d)) h₀ h₁
  have pop := bias_of_rows P a h meas raw move
  refine (abs_sub_le _ _ _).trans ((add_le_add comp pop).trans ?_)
  refine (add_le_add (add_le_add (add_le_add le_rfl size) le_rfl) le_rfl).trans_eq ?_
  unfold δ R h Q
  ring

#print axioms two_run_local_bound
#print axioms Heat.full_recovery

end SelfNormalized.TwoRunBounds
end
