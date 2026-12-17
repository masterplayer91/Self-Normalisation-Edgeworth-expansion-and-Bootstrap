import Self_Normalized_Bootstrap

/-! Theorem 3.7(ii). Exact empirical ranks for a sample with one isolating
column per row. The permutation argument uses the inclusive cdf at both
resampling levels, including on parents with duplicate rows. -/

open private SelfNormalized.EmpiricalCounterexample.observed_tail_vanishes
  SelfNormalized.EmpiricalCounterexample.scalar_isolation_rate
  SelfNormalized.TruncatedLognormal.observed_tail_vanishes
  SelfNormalized.TruncatedLognormal.scalar_isolation_rate from Self_Normalized_Bootstrap

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open Experiments EmpiricalProbability EmpiricalGrowth

variable {n p : ℕ}

abbrev Pick (n : ℕ) := Fin n → Fin n
abbrev MatrixData (n p : ℕ) := Fin p → Fin n → ℝ
def rows (X : MatrixData n p) : Rows n p := fun i j => X j i

/-- The extension at n=0 is immaterial for limits. For positive n this is
exactly the original Algorithm 3 predicate, on the transposed data array. -/
def accepts (hp : 0 < p) (X : MatrixData n p) (a : ℝ) : Prop :=
  letI : NeZero p := ⟨hp.ne'⟩
  ∀ [NeZero n], prepivot (rows X) a

section
variable [NeZero n] [NeZero p]

omit [NeZero p] in
lemma emp_all (x : Rows n p) (A : Set (Rows n p)) (h : ∀ f, selected x f ∈ A) :
    empirical x A = 1 := by
  unfold empirical
  simp [h]

omit [NeZero p] in
lemma emp_none (x : Rows n p) (A : Set (Rows n p)) (h : ∀ f, selected x f ∉ A) :
    empirical x A = 0 := by
  unfold empirical
  simp [h]

lemma rank_le_one (x : Rows n p) : empiricalRank x ≤ 1 := by
  unfold empiricalRank empirical
  apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card (Pick n))).2
  rw [one_mul]
  calc
    _ ≤ ∑ _ : Pick n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro f _
      split <;> norm_num
    _ = _ := by simp

lemma accept_of_rank_comparison (x : Rows n p) {a : ℝ} (ha : a ≤ 1)
    (hc : ∀ t : ℝ, t < empiricalRank x → empirical x {y | empiricalRank y ≤ t} < a) :
    prepivot x a := by
  refine le_csInf ⟨1,?_⟩ (fun t ht => le_of_not_gt fun h => not_le_of_gt (hc t h) ht)
  change a ≤ empirical x {y | empiricalRank y ≤ 1}
  rw [emp_all x _ (fun f => rank_le_one (selected x f))]
  exact ha

lemma permutation_zero (x : Rows n p) (f : Pick n) (hf : Function.Surjective f) :
    maximum .absolute (selected x f) ≤ maximum .absolute x := by
  let e := Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf,hf⟩
  have h := (maximum_le_iff .absolute x _).mp le_rfl
  apply (maximum_le_iff ..).mpr
  intro j
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  have hz : ∑ i, selected x f i j = 0 := by
    change ∑ i, (x (e i) j - (∑ k, x k j) / (n:ℝ)) = 0
    rw [Finset.sum_sub_distrib, e.sum_comp (fun i => x i j)]
    simp [hn, mul_div_cancel₀]
  have h0 := (abs_nonneg _).trans (show |component x j| ≤ _ from h j)
  simpa [coordScore,component,hz] using h0

/-- Every empirical rank dominates the probability of drawing a permutation.
Using the same index set for both ranks avoids any rounding convention. -/
theorem rank_min (x : Rows n p)
    (onlyPerm : ∀ f, maximum .absolute (selected x f) ≤ maximum .absolute x →
      Function.Surjective f) (y : Rows n p) : empiricalRank x ≤ empiricalRank y := by
  unfold empiricalRank empirical
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro f _
  split_ifs with hx hy hy
  · exact le_rfl
  · exact (hy (permutation_zero y f (onlyPerm f hx))).elim
  · norm_num
  · exact le_rfl

theorem accepts_if_permutations (x : Rows n p)
    (onlyPerm : ∀ f, maximum .absolute (selected x f) ≤ maximum .absolute x →
      Function.Surjective f) {a : ℝ} (ha : 0 < a) (hu : a ≤ 1) :
    prepivot x a := by
  apply accept_of_rank_comparison x hu
  intro t ht
  rw [emp_none x {y | empiricalRank y ≤ t} (fun f => not_le_of_gt (ht.trans_le (rank_min x onlyPerm (selected x f))))]
  exact ha

end

theorem isolated_accepts (hp : 0 < p) (X : MatrixData n p) {D B s a : ℝ}
    (hB : 0 ≤ B) (hD : 2*B < D)
    (hs : s < Real.sqrt n * (D-2*B)/(D+2*B))
    (iso : ∀ i, ∃ j, X j ∈ isolatorSet n i D B)
    (hX : EmpiricalCounterexample.observed hp abs X ≤ s)
    (ha : 0 < a) (hu : a ≤ 1) : accepts hp X a := by
  letI : NeZero p := ⟨hp.ne'⟩
  intro hn
  apply accepts_if_permutations _ _ ha hu
  intro f hf i
  by_contra! miss
  obtain ⟨j,hj⟩ := iso i
  have lo := isolated_column_forces_root (NeZero.pos n) i D B hB hD (X j) hj f miss
  have hmax : |empiricalColumn (X j) f| ≤ EmpiricalCounterexample.observed hp abs X :=
    (maximum_le_iff .absolute (selected (rows X) f) _).mp hf j
  exact (hs.trans_le (lo.trans ((le_abs_self _).trans (hmax.trans hX)))).false

theorem finite_failure_bound (hp : 0 < p) (ξ : Measure ℝ) [IsProbabilityMeasure ξ]
    {D B s a : ℝ} (hB : 0 ≤ B) (hD : 2*B < D)
    (hs : s < Real.sqrt n * (D-2*B)/(D+2*B)) (ha : 0<a) (hu : a≤1) :
    let μ := Measure.pi (fun _ : Fin p => Measure.pi (fun _ : Fin n => ξ))
    μ {X | ¬ accepts hp X a} ≤ μ {X | s < EmpiricalCounterexample.observed hp abs X} +
      (n:ℝ≥0∞)*(1-ξ (Iic (-(n:ℝ)*D))*(ξ (Icc (-B) B))^(n-1))^p := by
  intro μ
  let ν := Measure.pi (fun _ : Fin n => ξ)
  let Bad := fun i => (Set.univ.pi fun _ : Fin p => (isolatorSet n i D B)ᶜ)
  have sub : {X | ¬ accepts hp X a} ⊆ {X | s < EmpiricalCounterexample.observed hp abs X}
       ∪ ⋃ i, Bad i := by
    intro X hx
    by_cases h : s < EmpiricalCounterexample.observed hp abs X
    · exact Or.inl h
    right
    by_contra hb
    apply hx
    refine isolated_accepts hp X hB hD hs ?_ (le_of_not_gt h) ha hu
    intro i
    by_contra! no
    exact hb (mem_iUnion.mpr ⟨i,mem_univ_pi.mpr no⟩)
  refine (measure_mono sub).trans ((measure_union_le _ _).trans (add_le_add le_rfl ?_))
  refine (measure_iUnion_fintype_le _ _).trans ?_
  simp [Bad, μ, Measure.pi_pi, measure_compl (measurableSet_isolator ..) (measure_ne_top _ _),
    probability_isolator_iid]

end SelfNormalized.PrepivotFailure

namespace SelfNormalized.PrepivotFailure
open Experiments EmpiricalProbability EmpiricalGrowth

/-- Both uniform coverage and the limiting supremum of the absolute error. -/
def Fails {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (A : (n : ℕ) → Ω n → ℝ → Prop) (η : ℝ) : Prop :=
  Tendsto (fun n => ⨅ a : Icc η (1-η), μ n {z | A n z a}) atTop (𝓝 1) ∧
  Tendsto (fun n => ⨆ a : Icc η (1-η), |(μ n).real {z | A n z a} - (a:ℝ)|)
    atTop (𝓝 (1-η))

theorem fails_of_bad {Ω : ℕ → Type} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) (A : (n : ℕ) → Ω n → ℝ → Prop)
    {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2)
    (prob : ∀ᶠ n in atTop, IsProbabilityMeasure (μ n))
    (bd : ℕ → ℝ≥0∞) (lim : Tendsto bd atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ a : Icc η (1-η), μ n {z | ¬ A n z a} ≤ bd n) :
    Fails μ A η := by
  let C := fun n (a : Icc η (1-η)) => μ n {z | A n z a}
  let a₀ : Icc η (1-η) := ⟨η, le_rfl, by linarith⟩
  have upper : ∀ᶠ n in atTop, ∀ a, C n a ≤ 1 := by
    filter_upwards [prob] with n hn
    exact fun _ => prob_le_one
  have low : Tendsto (fun n => 1 - bd n) atTop (𝓝 1) := by
    simpa only [Function.comp_def,tsub_zero] using
      ((ENNReal.continuous_sub_left ENNReal.one_ne_top).tendsto 0).comp lim
  have hit : Tendsto (fun n => ⨅ a, C n a) atTop (𝓝 1) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low
      (h := fun _ : ℕ => (1:ℝ≥0∞)) tendsto_const_nhds
    · filter_upwards [prob,h] with n hn hn'
      apply le_iInf
      intro a
      apply tsub_le_iff_right.mpr
      have hu : {z | A n z a} ∪ {z | ¬ A n z a} = univ := by
        ext z; simp only [mem_union,mem_setOf_eq,mem_univ,iff_true]; exact em _
      have hh := measure_union_le (μ:=μ n) {z | A n z a} {z | ¬ A n z a}
      rw [hu,measure_univ] at hh
      exact hh.trans (add_le_add le_rfl (hn' a))
    · filter_upwards [upper] with n hn
      exact (iInf_le (C n) a₀).trans (hn a₀)
  exact ⟨hit, CoverageError.central_error_limit ep.le eh C upper hit⟩

theorem iid_prepivot_failure (ξ : ℕ → Measure ℝ) [∀ n, IsProbabilityMeasure (ξ n)]
    {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2)
    (obs : Tendsto (fun n =>
      Measure.pi (fun _ : Fin (dim n) => Measure.pi (fun _ : Fin n => ξ n))
        {X | threshold n < EmpiricalCounterexample.observed (dim_pos n) abs X})
        atTop (𝓝 0))
    (iso : Tendsto (fun n : ℕ => (n:ℝ≥0∞)*
      (1-ξ n (Iic (-(n:ℝ)*n))*(ξ n (Icc (-Real.sqrt n) (Real.sqrt n)))^(n-1))^(dim n))
        atTop (𝓝 0)) :
    Fails (fun n => Measure.pi (fun _ : Fin (dim n) => Measure.pi (fun _ : Fin n => ξ n)))
      (fun n => accepts (dim_pos n)) η := by
  apply fails_of_bad _ _ ep eh _ _ (by simpa only [zero_add] using obs.add iso)
  · filter_upwards [eventual_separation] with n hn
    intro a
    exact finite_failure_bound (dim_pos n) (ξ n) hn.1 hn.2.1 hn.2.2
      (ep.trans_le a.2.1) (a.2.2.trans (by linarith))
  · exact Eventually.of_forall fun n => by
      constructor
      simp only [Measure.pi_univ,measure_univ,Finset.prod_const_one]

/-- The same fixed distribution G + sign * exp Z as in the direct counterexample. -/
theorem lognormal {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2) :
    Fails EmpiricalCounterexample.sampleLaw (fun n => accepts (dim_pos n)) η :=
  iid_prepivot_failure (fun _ => Lognormal.entryLaw) ep eh
    (SelfNormalized.EmpiricalCounterexample.observed_tail_vanishes abs (fun _ => le_rfl))
    SelfNormalized.EmpiricalCounterexample.scalar_isolation_rate

/-- The capped triangular array, using the same ideal empirical rank. -/
theorem capped_lognormal {η : ℝ} (ep : 0 < η) (eh : η ≤ 1/2) :
    Fails TruncatedLognormal.sampleLaw (fun n => accepts (dim_pos n)) η :=
  iid_prepivot_failure TruncatedLognormal.entryLaw ep eh
    (SelfNormalized.TruncatedLognormal.observed_tail_vanishes abs (fun _ => le_rfl))
    SelfNormalized.TruncatedLognormal.scalar_isolation_rate

end SelfNormalized.PrepivotFailure

#print axioms SelfNormalized.PrepivotFailure.lognormal
#print axioms SelfNormalized.PrepivotFailure.capped_lognormal
