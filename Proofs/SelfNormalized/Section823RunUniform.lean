import SelfNormalized.Section823RunCoverage
open Real MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.Specification (momentBound)
open OrdinaryWildThreeHalves (logSize logSize_ge_one)
set_option maxHeartbeats 1000000
variable {n p : ℕ}

variable [NeZero p] {A B η a M : ℝ}

/-- Four separate analytic estimates at one nominal level. The trial
CDF expansion is the one supplied by RankExpansion. The population
correction D is scaled by 1/n here. Neither of the two population inputs
contains a multiplier quantile, or the acceptance probability of a
two-run rule. The constants may depend on p, P and η. -/
def RunEstimates (P : RowLaw p) (n : ℕ) (η a A B E : ℝ) : Prop :=
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  ∃ (h₀ h₁ : Rows n p → ℝ → ℝ) (D : ℝ),
    Measurable (fun x => h₀ x a + h₁ x a) ∧
    Q.real {x | sixthWidth x ≤ fitRadius η A B ∧
      ¬ RankExpansion x η a (sixthWidth x) A B (h₀ x) (h₁ x)} ≤ E ∧
    Q.real {x | |rawRank x - (a - (h₀ x a + h₁ x a))| ≤ cutoffCost A B * sixthWidth x} ≤ E ∧
    |Q.real {x | rawRank x ≤ a} - (a + D/n)| ≤ E ∧
    |rankMove P a (fun x => h₀ x a + h₁ x a) + D/n| ≤ E

theorem coverage_of_estimates [NeZero n] (P : RowLaw p)
    (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2) (cent : a ∈ Icc η (1-η))
    (an : 0 ≤ A) (bn : 0 ≤ B) {E : ℝ} (est : RunEstimates P n η a A B E) :
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a - a| ≤
      ((1+p*M)/fitRadius η A B)/(n:ℝ)^2 + 4*E := by
  obtain ⟨h₀,h₁,D,meas,bad,strip,raw,move⟩ := est
  have bnd := two_run_pointwise P M hm ep eu cent an bn h₀ h₁ meas (D/n)
  exact bnd.trans ((add_le_add (add_le_add (add_le_add le_rfl bad) strip)
    (add_le_add raw move)).trans_eq (by ring))

/-- Any finitely many short samples cost a finite multiple of n⁻²,
including singular or identically zero designs. -/
theorem run_small (P : RowLaw p) [NeZero n]
    (ep : 0 < η) (cent : a ∈ Icc η (1-η)) {N : ℕ} (small : n ≤ N) :
    |coverage P (twoRun (n:=n) runOneLaw runTwoLaw) a - a| ≤ (N:ℝ)^2/(n:ℝ)^2 := by
  let Q := Measure.pi (fun _ : Fin n => (P : Measure (Fin p → ℝ)))
  letI : IsProbabilityMeasure Q := Measure.pi.instIsProbabilityMeasure _
  let S := {x : Rows n p | twoRun runOneLaw runTwoLaw x a}
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have unit : |Q.real S - a| ≤ 1 := by
    exact abs_le.mpr ⟨by linarith [cent.2, measureReal_nonneg (μ:=Q) (s:=S)],
      by linarith [cent.1, show Q.real S ≤ 1 from measureReal_le_one]⟩
  exact unit.trans ((one_le_div (by positivity)).mpr
    (pow_le_pow_left₀ np.le (by exact_mod_cast small) 2))

/-- Transfer any rate dominating n⁻². Only sufficiently large sample sizes
need the analytic estimates. The law and dimension are held fixed. -/
theorem run_uniform (P : RowLaw p) (hm : momentBound P 6 M) (ep : 0 < η) (eu : η < 1/2)
    (an : 0 ≤ A) (bn : 0 ≤ B) (N : ℕ) (K : ℝ) (R : ℕ → ℝ)
    (floor : ∀ n : ℕ, ∀ [NeZero n], 1/(n:ℝ)^2 ≤ R n)
    (est : ∀ n : ℕ, ∀ [NeZero n], N ≤ n → ∀ a ∈ Icc η (1-η),
      RunEstimates P n η a A B (K*R n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ [NeZero n],
      uniformError P (twoRun (n:=n) runOneLaw runTwoLaw) η ≤ C * R n := by
  let c := (1+p*M)/fitRadius η A B
  let C := 1+(N:ℝ)^2+|c|+4*|K|
  refine ⟨C, by unfold C; positivity, ?_⟩
  intro n inst
  have non : (Icc η (1-η)).Nonempty := ⟨η, le_rfl, by linarith⟩
  apply csSup_le (non.image _)
  rintro _ ⟨a,cent,rfl⟩
  have f := floor n
  have rn : 0 ≤ R n := le_trans (by positivity) f
  by_cases large : N ≤ n
  · refine (coverage_of_estimates P hm ep eu cent an bn (est n large a cent)).trans ?_
    have bound : c/(n:ℝ)^2 ≤ |c| * R n := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul (le_abs_self _) f (by positivity) (abs_nonneg _)
    change c/(n:ℝ)^2 + _ ≤ _
    refine (add_le_add bound (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_abs_self K) rn) (by norm_num : (0:ℝ) ≤ 4))).trans ?_
    rw [← mul_assoc, ← add_mul]
    apply mul_le_mul_of_nonneg_right _ rn
    unfold C
    linarith [sq_nonneg (N:ℝ)]
  · refine (run_small P ep cent (le_of_not_ge large)).trans ?_
    rw [div_eq_mul_one_div]
    exact mul_le_mul (by unfold C; linarith [abs_nonneg c, abs_nonneg K]) f
      (by positivity) (by unfold C; positivity)

theorem inverse_square_le_relaxed (n p : ℕ) [NeZero n] [NeZero p] :
    1/(n:ℝ)^2 ≤ (logSize n p^3/n)^2 := by
  rw [div_pow]
  exact div_le_div_of_nonneg_right (one_le_pow₀ (one_le_pow₀ (logSize_ge_one n p))) (sq_nonneg _)

/-- Conditional form of the relaxed Theorem 4.4 target, for the specified
two multiplier laws. The four analytic estimates remain hypotheses. -/
theorem run_relaxed (P : RowLaw p) (hm : momentBound P 6 M)
    (ep : 0 < η) (eu : η < 1/2) (an : 0 ≤ A) (bn : 0 ≤ B) (N : ℕ) (K : ℝ)
    (est : ∀ n : ℕ, ∀ [NeZero n], N ≤ n → ∀ a ∈ Icc η (1-η),
      RunEstimates P n η a A B (K*(logSize n p^3/n)^2)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ [NeZero n],
      uniformError P (twoRun (n:=n) runOneLaw runTwoLaw) η ≤ C * (logSize n p^3/n)^2 :=
  run_uniform P hm ep eu an bn N K (fun n => (logSize n p^3/n)^2)
    (fun n _ => inverse_square_le_relaxed n p) est

/-- At the unrelaxed scale the same reduction gives the exact quantifiers
in the companion's TwoRunAtLaw specification. -/
theorem run_exact (P : RowLaw p) (hm : momentBound P 6 M)
    (ep : 0 < η) (eu : η < 1/2) (an : 0 ≤ A) (bn : 0 ≤ B) (N : ℕ) (K : ℝ)
    (est : ∀ n : ℕ, ∀ [NeZero n], N ≤ n → ∀ a ∈ Icc η (1-η),
      RunEstimates P n η a A B (K/(n:ℝ)^2)) :
    SelfNormalized.Specification.TwoRunAtLaw P runOneLaw runTwoLaw η := by
  simpa only [SelfNormalized.Specification.TwoRunAtLaw, mul_one_div] using
    run_uniform P hm ep eu an bn N K (fun n => 1/(n:ℝ)^2)
      (fun _ _ => le_rfl) (by simpa only [mul_one_div] using est)

#print axioms run_relaxed
#print axioms run_exact

end SelfNormalized.TwoRunBounds
end
