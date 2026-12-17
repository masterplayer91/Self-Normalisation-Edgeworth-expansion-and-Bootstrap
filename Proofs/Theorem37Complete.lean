import PolynomialLaw37
import EmpiricalCompanion37

/-! Theorem 3.7(i) in a single declaration on the observed iid array.
All levels in the direct-quantile extension may depend on the data. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalSection3
open PolynomialJoint Experiments EmpiricalProbability EmpiricalRankEvents PrepivotFailure

abbrev AdaptiveLevel := (n : ℕ) → ℝ → MatrixData n (size n) → ℝ

def directEvent (r : Target) (u : AdaptiveLevel) (n : ℕ) (X : MatrixData n (size n)) (a : ℝ) :=
  PolynomialObserved.maximum (size_pos n) (coordScore r) X ≤
    leftQuantile (exactOuterLaw (size_pos n) (coordScore r) X) (ENNReal.ofReal (u n a X))

def AdaptiveConclusion (η : ℝ) : Prop :=
  ∀ (r : Target) (u : AdaptiveLevel),
    (∀ n (a : Icc η (1-η)) X, u n a X ∈ Icc (η/2) (1-η/2)) →
    Fails polynomialLaw (directEvent r u) η

/-- Even at arbitrary admissible ranks the outer-measure limits follow by monotonicity.
In particular this applies to all the measurable critical levels in the theorem. -/
theorem adaptive_3_7_i {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) : AdaptiveConclusion η := by
  intro r u hu
  letI : Nonempty (Icc η (1-η)) := ⟨⟨η,le_rfl,by linarith⟩⟩
  have hφ : Measurable (coordScore r) ∧
      (∀ t, t ≤ coordScore r t) ∧ (∀ t, coordScore r t ≤ |t|) := by
    cases r
    · exact ⟨measurable_id,fun _ => le_rfl,le_abs_self⟩
    · exact ⟨measurable_id.abs,le_abs_self,fun _ => le_rfl⟩
  let C (n : ℕ) (a : Icc η (1-η)) := polynomialLaw n {X | directEvent r u n X a}
  have hc : Tendsto (fun n => ⨅ a, C n a) atTop (𝓝 1) := by
    apply iid_uniform_coverage (coordScore r) hφ.1 hφ.2.1 hφ.2.2
      (fun n (a : Icc η (1-η)) X => ENNReal.ofReal (u n a X)) (ENNReal.ofReal (η/2))
      (ENNReal.ofReal_pos.mpr (by positivity))
    · rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    · intro n a X
      refine ⟨ENNReal.ofReal_le_ofReal (hu n a X).1,?_⟩
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith [(hu n a X).2])
  refine ⟨hc,CoverageError.central_error_limit ep.le eh C ?_ hc⟩
  filter_upwards [eventually_ge_atTop 3] with n hn
  letI := marginal_probability hn
  letI : IsProbabilityMeasure (polynomialLaw n) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin (size n) =>
      Measure.pi fun _ : Fin n => marginal n)
    exact ⟨by simp only [Measure.pi_univ,measure_univ,Finset.prod_const_one]⟩
  exact fun _ => prob_le_one

/-- Theorem 3.7(i), including the population properties, the four coverage
conclusions and the extension to data-dependent direct quantiles. -/
theorem theorem_3_7_i_complete {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) :
    (∀ n, 3 ≤ n → Population37 n) ∧
    (∀ j : Method, Fails polynomialLaw (fun n => event (size_pos n) j η) η) ∧
    AdaptiveConclusion η :=
  ⟨fun _ hn => population_3_7_i hn, theorem_3_7_i ep eh, adaptive_3_7_i ep eh⟩

end SelfNormalized.EmpiricalSection3
#print axioms SelfNormalized.EmpiricalSection3.adaptive_3_7_i
#print axioms SelfNormalized.EmpiricalSection3.theorem_3_7_i_complete
