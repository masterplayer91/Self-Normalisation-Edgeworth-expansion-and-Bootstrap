import EmpiricalTheorem37
import EmpiricalRankLaws

/-! A statement using exactly the method index and acceptance predicates
of Proposition 3.6. All three laws below are measures on the observed
array, with no ancillary marks in the space on which coverage is computed.
The order of the two finite indices is transposed by 'rows'. -/
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.EmpiricalSection3
open Experiments EmpiricalRankEvents EmpiricalTheorem37 PrepivotFailure
open PolynomialJoint EmpiricalGrowth

def event {n p : ℕ} (hp : 0<p) (j : Method) (η : ℝ) (X : MatrixData n p) (a : ℝ) : Prop :=
  letI : NeZero p := ⟨hp.ne'⟩
  ∀ [NeZero n], rule j η (rows X) a

lemma event_measurable {n p : ℕ} (hn : 0<n) (hp : 0<p) (j : Method)
    {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) (a : Icc η (1-η)) :
    MeasurableSet {X : MatrixData n p | event hp j η X a} := by
  letI : NeZero n := ⟨hn.ne'⟩
  letI : NeZero p := ⟨hp.ne'⟩
  have eq : {X : MatrixData n p | event hp j η X a} =
      {X | pivot j η (rows X) < (a:ℝ)} := by
    ext X
    have h := rule_iff j (rows X) ep (by linarith) (ep.trans_le a.2.1) (by linarith [a.2.2])
    exact ⟨fun h' => h.mp (@h' inferInstance),fun h' => @fun _ => h.mpr h'⟩
  rw [eq]
  have mr : Measurable (rows (n:=n) (p:=p)) := by unfold rows; fun_prop
  exact ((pivot_measurable j η).comp mr) measurableSet_Iio

abbrev polynomialLaw (n : ℕ) :=
  iidTable (RareColumns.cellRate n) (PolynomialScales.A n) n (size n)

lemma transport {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) (j : Method)
    (h : Fails original (fun n z => event (size_pos n) j η (tab n z)) η) :
    Fails polynomialLaw (fun n => event (size_pos n) j η) η := by
  have eq : ∀ᶠ n : ℕ in atTop, ∀ a : Icc η (1-η),
      original n {z | event (size_pos n) j η (tab n z) a} =
      polynomialLaw n {x | event (size_pos n) j η x a} := by
    have hg := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
    filter_upwards [eventually_ge_atTop 2,hg.eventually_ge_atTop 1] with n hn hl
    obtain ⟨h0,h1,-⟩ := RareColumns.rate_constraints (by exact_mod_cast hn) hl
    intro a
    have g := law_data_table (p:=size n) (PolynomialScales.A n) h0 h1
    exact g.measure_preimage (event_measurable (by omega) (size_pos n) j ep eh a).nullMeasurableSet
  constructor
  · apply h.1.congr'
    exact eq.mono fun n hn => iInf_congr hn
  · apply h.2.congr'
    filter_upwards [eq] with n hn
    apply iSup_congr
    intro a
    simp only [measureReal_def,hn a]

/-- For the fourth moment example the direct procedures require no extra bounds. -/
theorem polynomial_direct {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2)
    (j : Method) (hj : j ≠ .prepivotAbsolute) :
    Fails polynomialLaw (fun n => event (size_pos n) j η) η := by
  apply transport ep eh
  cases j with
  | directUpper => exact theorem_3_7_i ep eh .upper
  | calibratedUpper => exact theorem_3_7_i ep eh .calibrated
  | directAbsolute => exact theorem_3_7_i ep eh .absolute
  | prepivotAbsolute => exact (hj rfl).elim

/-- Algorithm 3 on the iid polynomial-dimensional table. -/
theorem polynomial_prepivot {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) :
    Fails polynomialLaw (fun n => event (size_pos n) .prepivotAbsolute η) η :=
  transport ep eh .prepivotAbsolute (PrepivotFailure.polynomial ep eh)

/-- Theorem 3.7(i). Both coverage limits hold for each of the four rules. -/
theorem theorem_3_7_i {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) (j : Method) :
    Fails polynomialLaw (fun n => event (size_pos n) j η) η := by
  by_cases h : j = .prepivotAbsolute
  · subst j
    exact polynomial_prepivot ep eh
  · exact polynomial_direct ep eh j h

/-- No analytic hypotheses on either lognormal construction. This theorem
includes Algorithm 3 for the very same laws, level range and dimensions. -/
theorem lognormal_all {η : ℝ} (ep : 0<η) (eh : η ≤ 1/2) (j : Method) :
    Fails EmpiricalCounterexample.sampleLaw (fun n => event (dim_pos n) j η) η ∧
    Fails TruncatedLognormal.sampleLaw (fun n => event (dim_pos n) j η) η := by
  obtain ⟨⟨h,h'⟩,⟨k,k'⟩⟩ := theorem_3_7_ii ep eh
  cases j with
  | directUpper => exact ⟨h .upper,k .upper⟩
  | calibratedUpper => exact ⟨h .calibrated,k .calibrated⟩
  | directAbsolute => exact ⟨h .absolute,k .absolute⟩
  | prepivotAbsolute => exact ⟨h',k'⟩
end SelfNormalized.EmpiricalSection3
#print axioms SelfNormalized.EmpiricalSection3.polynomial_direct
#print axioms SelfNormalized.EmpiricalSection3.polynomial_prepivot
#print axioms SelfNormalized.EmpiricalSection3.lognormal_all
#print axioms SelfNormalized.EmpiricalSection3.theorem_3_7_i
