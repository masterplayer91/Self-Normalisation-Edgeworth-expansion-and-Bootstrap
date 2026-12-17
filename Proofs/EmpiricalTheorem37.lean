import DoubleDrawFinish

/-! Endpoints in terms of the four manuscript acceptance events.
The first three procedures are instances of the existing direct-quantile
results. The last is the rank comparison and is kept separate. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalTheorem37
open Experiments EmpiricalProbability PrepivotFailure EmpiricalGrowth
variable {n p : ℕ}

inductive DirectRule where
| upper | calibrated | absolute

def face : DirectRule → Target
  | .absolute => .absolute
  | _ => .upper

/-- On positive samples these are the original Algorithm 1 and Algorithm 2 predicates. -/
def useRule (r : DirectRule) (η : ℝ) (hp : 0 < p) (X : MatrixData n p) (a : ℝ) : Prop :=
  letI : NeZero p := ⟨hp.ne'⟩
  ∀ [NeZero n], match r with
  | .upper => empiricalSingle .upper (rows X) a
  | .calibrated => empiricalDouble .upper (rows X) η a
  | .absolute => empiricalSingle .absolute (rows X) a

def level (r : DirectRule) (η : ℝ) (hp : 0 < p) (X : MatrixData n p) (a : ℝ) : ℝ≥0∞ :=
  letI : NeZero p := ⟨hp.ne'⟩
  if hn : n = 0 then ENNReal.ofReal (η/2) else
    letI : NeZero n := ⟨hn⟩
    match r with
    | .calibrated => ENNReal.ofReal (calibratedLevel empirical .upper (rows X) η a)
    | _ => ENNReal.ofReal a

lemma rank_bounds (r : DirectRule) {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2)
    (hp : 0 < p) (X : MatrixData n p) (a : Icc η (1-η)) :
    ENNReal.ofReal (η/2) ≤ level r η hp X a ∧ level r η hp X a < 1 := by
  have f (u : ℝ) (lo : η/2 ≤ u) (hi : u ≤ 1-η/2) :
      ENNReal.ofReal (η/2) ≤ ENNReal.ofReal u ∧ ENNReal.ofReal u < 1 :=
    ⟨ENNReal.ofReal_le_ofReal lo,by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)⟩
  unfold level
  split_ifs with hn
  · exact f _ le_rfl (by linarith)
  letI : NeZero n := ⟨hn⟩
  letI : NeZero p := ⟨hp.ne'⟩
  have h := AlgorithmBridge.calibrated_rank_mem empirical .upper (rows X) (show η ≤ 1 by linarith) a
  cases r
  · exact f _ (by linarith [a.2.1]) (by linarith [a.2.2])
  · exact f _ h.1 h.2
  · exact f _ (by linarith [a.2.1]) (by linarith [a.2.2])

lemma as_event (r : DirectRule) (η : ℝ) (hp : 0 < p) (X : MatrixData n p) (a : ℝ)
    (hn : 0<n) :
    useRule r η hp X a ↔
    EmpiricalCounterexample.observed hp (coordScore (face r)) X ≤
      leftQuantile (exactOuterLaw hp (coordScore (face r)) X) (level r η hp X a) := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero p := ⟨hp.ne'⟩
  unfold useRule level
  rw [dif_neg hn.ne']
  cases r
  · exact ⟨fun h => (AlgorithmBridge.direct_event .upper (rows X) a).mp (@h inferInstance),
      fun h => @fun _ => (AlgorithmBridge.direct_event .upper (rows X) a).mpr h⟩
  · exact ⟨fun h => (AlgorithmBridge.double_event .upper (rows X) η a).mp (@h inferInstance),
      fun h => @fun _ => (AlgorithmBridge.double_event .upper (rows X) η a).mpr h⟩
  · exact ⟨fun h => (AlgorithmBridge.direct_event .absolute (rows X) a).mp (@h inferInstance),
      fun h => @fun _ => (AlgorithmBridge.direct_event .absolute (rows X) a).mpr h⟩

abbrev Three {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) {d : ℕ → ℕ} (hp : ∀ n, 0 < d n)
    (X : (n : ℕ) → Ω n → MatrixData n (d n)) (η : ℝ) :=
  ∀ r, Fails μ (fun n z => useRule r η (hp n) (X n z)) η

abbrev Four {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) {d : ℕ → ℕ} (hp : ∀ n, 0 < d n)
    (X : (n : ℕ) → Ω n → MatrixData n (d n)) (η : ℝ) :=
  Three μ hp X η ∧ Fails μ (fun n z => accepts (hp n) (X n z)) η

theorem direct_transfer {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) {d : ℕ → ℕ} (hp : ∀ n, 0 < d n)
    (X : (n : ℕ) → Ω n → MatrixData n (d n)) {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2)
    (prob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (high : ∀ (φ : ℝ → ℝ), Measurable φ → (∀ t, t ≤ φ t) → (∀ t, φ t ≤ |t|) →
      ∀ rank : (n : ℕ) → Icc η (1-η) → Ω n → ℝ≥0∞,
      (∀ n a x, ENNReal.ofReal (η/2) ≤ rank n a x ∧ rank n a x < 1) →
      Tendsto (fun n => ⨅ a, μ n {z | EmpiricalCounterexample.observed (hp n) φ (X n z) ≤
        leftQuantile (exactOuterLaw (hp n) φ (X n z)) (rank n a z)}) atTop (𝓝 1)) :
    Three μ hp X η := by
  intro r
  have hφ (s : Target) : Measurable (coordScore s) ∧
      (∀ t, t ≤ coordScore s t) ∧ (∀ t, coordScore s t ≤ |t|) := by
    cases s
    · exact ⟨measurable_id,fun _ => le_rfl,le_abs_self⟩
    · exact ⟨measurable_id.abs,le_abs_self,fun _ => le_rfl⟩
  obtain ⟨m,l,u⟩ := hφ (face r)
  have H := high _ m l u (fun n a z => level r η (hp n) (X n z) a)
    (fun n a z => rank_bounds r ep eh (hp n) (X n z) a)
  let C (n : ℕ) (a : Icc η (1-η)) := μ n {z | useRule r η (hp n) (X n z) a}
  have hc : Tendsto (fun n => ⨅ a, C n a) atTop (𝓝 1) := by
    apply H.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    apply iInf_congr
    intro a
    exact congrArg (μ n) (Set.ext (fun z => (as_event r η (hp n) (X n z) a hn).symm))
  refine ⟨hc,CoverageError.central_error_limit ep.le eh C ?_ hc⟩
  filter_upwards [prob] with n hn
  exact fun _ => prob_le_one

/-- The three direct rules in the polynomial example. -/
theorem theorem_3_7_i {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2) :
    Three original PolynomialJoint.size_pos tab η := by
  letI : Nonempty (Icc η (1-η)) := ⟨⟨η,le_rfl,by linarith⟩⟩
  apply direct_transfer _ _ _ ep eh eventually_prob
  intro φ m l u rank hr
  exact PolynomialCoverage.uniform_coverage φ m l u rank _
    (ENNReal.ofReal_pos.mpr (by positivity))
    (by rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)) hr

/-- All four rules, for both the fixed and the capped lognormal laws. -/
theorem theorem_3_7_ii {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2) :
    Four EmpiricalCounterexample.sampleLaw dim_pos (fun _ => id) η ∧
    Four TruncatedLognormal.sampleLaw dim_pos (fun _ => id) η := by
  letI : Nonempty (Icc η (1-η)) := ⟨⟨η,le_rfl,by linarith⟩⟩
  refine ⟨⟨direct_transfer _ _ _ ep eh ?_ ?_,PrepivotFailure.lognormal ep eh⟩,
          ⟨direct_transfer _ _ _ ep eh ?_ ?_,PrepivotFailure.capped_lognormal ep eh⟩⟩
  · exact Eventually.of_forall (fun n => ⟨by
      simp only [EmpiricalCounterexample.sampleLaw, Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩)
  · intro φ _ l u rank hr
    exact EmpiricalCounterexample.lognormal_uniform_coverage φ l u rank _
      (ENNReal.ofReal_pos.mpr (by positivity)) hr
  · exact Eventually.of_forall (fun n => ⟨by
      simp only [TruncatedLognormal.sampleLaw, Measure.pi_univ, measure_univ, Finset.prod_const_one]⟩)
  · intro φ _ l u rank hr
    exact TruncatedLognormal.lognormal_uniform_coverage φ l u rank _
      (ENNReal.ofReal_pos.mpr (by positivity)) hr

/-- All four empirical methods on the same marked Gaussian sample. -/
theorem theorem_3_7_i_with_prepivot {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2) :
    Four original PolynomialJoint.size_pos tab η :=
  ⟨theorem_3_7_i ep eh,PrepivotFailure.polynomial ep eh⟩
end SelfNormalized.EmpiricalTheorem37
#print axioms SelfNormalized.EmpiricalTheorem37.theorem_3_7_i
#print axioms SelfNormalized.EmpiricalTheorem37.theorem_3_7_ii
#print axioms SelfNormalized.EmpiricalTheorem37.theorem_3_7_i_with_prepivot
