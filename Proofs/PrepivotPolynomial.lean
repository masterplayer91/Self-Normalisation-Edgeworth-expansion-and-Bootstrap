import PrepivotRowCount
import PrepivotComparison

/-! Theorem 3.7(i), Algorithm 3. This file gives the finite noncoverage
inequality and the limit conditional on two small joint probabilities.
Both inputs concern raw maxima and counts, neither involves a quantile,
a fitted rank, or a coverage probability. DoubleDrawFinish.lean proves both inputs
and applies this reduction to the full polynomial construction. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open PolynomialJoint Experiments EmpiricalProbability

abbrev tab (n : ℕ) (z : recordSpace n) := data (PolynomialScales.A n) z
abbrev target (n : ℕ) (z : recordSpace n) := accepts (size_pos n) (tab n z)
def radius (n : ℕ) : ℝ := Real.exp (-4 * width n)/2
def outerMax (n : ℕ) (z : recordSpace n) (f : Pick n) :=
  outerScore (size_pos n) abs (tab n z) f
def innerMax (n : ℕ) (z : recordSpace n) (f g : Pick n) :=
  outerScore (size_pos n) abs (fun j k => selected (rows (tab n z)) f k j) g

/-- The outer draw misses a marked row without making the maximum large. -/
def outerException (n : ℕ) : Set (recordSpace n × Pick n) :=
  {w | ((marked w.1).card:ℝ) ≤ 2*width n ∧ ¬ hits (marked w.1) w.2 ∧
    outerMax n w.1 w.2 ≤ PolynomialScales.t n}

/-- The inner draw keeps all surviving marks but the maximum is large. -/
def innerException (n : ℕ) : Set ((recordSpace n × Pick n) × Pick n) :=
  {w | ((marked w.1.1).card:ℝ) ≤ 2*width n ∧ survives (marked w.1.1) w.1.2 w.2 ∧
    PolynomialScales.t n < innerMax n w.1.1 w.1.2 w.2}

abbrev outerCost (n : ℕ) :=
  joint n (outerException n) / ENNReal.ofReal (radius n)
abbrev innerCost (n : ℕ) :=
  ((joint n).prod (resamplingLaw n)) (innerException n) / ENNReal.ofReal (radius n)

def inverted (n : ℕ) : Set (recordSpace n × Pick n) :=
  {w | ∃ (_hn : NeZero n) (_hp : NeZero (size n)),
    empiricalRank (selected (rows (tab n w.1)) w.2) < empiricalRank (rows (tab n w.1))}

private theorem small_width {n : ℕ} (hn : 16 ≤ n) : 4*width n ≤ n := by
  have hr : 16 ≤ (n:ℝ) := by exact_mod_cast hn
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < (n:ℝ))
  have sq : width n ^ 2 = Real.log n := Real.sq_sqrt (Real.log_nonneg (by linarith))
  nlinarith [sq_nonneg (width n - 2),sq_nonneg (width n - 4),sq_nonneg ((n:ℝ)-16)]

theorem inversion_bound {n : ℕ} (hn : 16 ≤ n) :
    joint n (inverted n) ≤
      original n {z | PolynomialScales.t n < PolynomialObserved.maximum (size_pos n) abs (tab n z)} +
      original n {z | 2 * width n < ((marked z).card:ℝ)} +
      joint n {w | outerMax n w.1 w.2 ≤ PolynomialScales.t n} +
      joint n {w | hits (marked w.1) w.2} + outerCost n + innerCost n := by
  letI := draws_prob n
  let A := {z : recordSpace n | PolynomialScales.t n <
    PolynomialObserved.maximum (size_pos n) abs (tab n z)}
  let B := {z : recordSpace n | 2 * width n < ((marked z).card:ℝ)}
  let C := {w : recordSpace n × Pick n | outerMax n w.1 w.2 ≤ PolynomialScales.t n}
  let D := {w : recordSpace n × Pick n | hits (marked w.1) w.2}
  let E := {z : recordSpace n | radius n ≤ freq (fun f => (z,f) ∈ outerException n)}
  let F := {w : recordSpace n × Pick n | radius n ≤ freq (fun g => (w,g) ∈ innerException n)}
  let lift (U : Set (recordSpace n)) := U ×ˢ (Set.univ : Set (Pick n))
  have pr (U : Set (recordSpace n)) : joint n (lift U) = original n U := by
    rw [show joint n (lift U) = _ from Measure.prod_prod (μ:=original n)
      (ν:=resamplingLaw n) U (Set.univ : Set (Pick n)),measure_univ,mul_one]
  have sub : inverted n ⊆ lift A ∪ lift B ∪ C ∪ D ∪ lift E ∪ F := by
    rintro ⟨z,f⟩ ⟨hn',hp',hh⟩
    by_contra h
    simp only [mem_union,not_or] at h
    obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := h
    have low : maximum .absolute (rows (tab n z)) ≤ PolynomialScales.t n :=
      le_of_not_gt fun h => ha ⟨h,mem_univ _⟩
    have few : ((marked z).card:ℝ) ≤ 2 * width n :=
      le_of_not_gt fun h => hb ⟨h,mem_univ _⟩
    have hsn : 2*(marked z).card ≤ n := by
      have : 2*((marked z).card:ℝ) ≤ n := by linarith [small_width hn]
      exact_mod_cast this
    have gap : 2*radius n ≤ Real.exp (-2*((marked z).card:ℝ)) := by
      unfold radius
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact Real.exp_le_exp.mpr (by linarith)
    apply (not_le_of_gt hh)
    refine compare_two_ranks (marked z) (rows (tab n z)) (PolynomialScales.t n) (radius n) f
      hsn gap low (lt_of_not_ge hc) hd ?_ ?_
    · exact (freq_mono (B:=fun g => (z,g) ∈ outerException n) (fun g hg => ⟨few,hg⟩)).trans
        (le_of_not_ge (fun hr => he ⟨hr,mem_univ _⟩))
    · exact (freq_mono (B:=fun g => ((z,f),g) ∈ innerException n) (fun g hg => ⟨few,hg⟩)).trans
        (le_of_not_ge hf)
  have rd : 0 < radius n := by unfold radius; positivity
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add ?_
    (conditional_markov (joint n) (innerException n) rd)))
  refine (measure_union_le _ _).trans (add_le_add ?_
    ((pr E).le.trans (conditional_markov (original n) (outerException n) rd)))
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
  exact (measure_union_le _ _).trans (add_le_add (pr A).le (pr B).le)

/-- Exact limiting statements, with the two component estimates exposed. -/
theorem polynomial_of_two_bounds {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2)
    (out : Tendsto outerCost atTop (𝓝 0))
    (inn : Tendsto innerCost atTop (𝓝 0)) : Fails original target η := by
  have rank : Tendsto (fun n => joint n (inverted n)) atTop (𝓝 0) := by
    have obs := PolynomialObserved.observed_tail_vanishes abs (fun _ => le_rfl)
    have draw := PolynomialJoint.outer_tail_vanishes abs measurable_id.abs le_abs_self
    have bd := ((((obs.add mass_vanish).add draw).add hits_vanish).add out).add inn
    simp only [zero_add] at bd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun _ : ℕ => (0:ℝ≥0∞))
      tendsto_const_nhds bd (Eventually.of_forall (fun _ => zero_le _))
      ((eventually_ge_atTop 16).mono (fun _ hn => inversion_bound hn))
  have div : Tendsto (fun n => joint n (inverted n) / ENNReal.ofReal η) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.zero_div] using
      ((ENNReal.continuous_div_const _ (ENNReal.ofReal_pos.mpr ep).ne').tendsto 0).comp rank
  apply fails_of_bad original target ep eh eventually_prob _ div
  filter_upwards [eventually_ge_atTop 1] with n hn
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (size n) := ⟨(size_pos n).ne'⟩
  intro a
  refine le_trans (measure_mono ?_) (conditional_markov (original n) (inverted n) ep)
  intro z hz
  have ha : (a:ℝ) ≤ 1 := a.2.2.trans (by linarith)
  have hnac : ¬ prepivot (rows (tab n z)) a := fun h => hz (@fun _ => h)
  exact (a.2.1.trans (rank_rejection _ ha hnac)).trans
    (freq_mono (fun _ h => ⟨inferInstance,inferInstance,h⟩))
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.polynomial_of_two_bounds
