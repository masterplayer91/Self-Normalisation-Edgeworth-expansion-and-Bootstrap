import PrepivotRetention

/-! Comparison of the two inclusive ranks and transfer to the original
acceptance event. A frequency is always computed with the exact uniform
law on ordered resamples. -/

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section
namespace SelfNormalized.PrepivotFailure
open Experiments EmpiricalProbability
variable {n p : ℕ}

lemma freq_prob (A : Pick n → Prop) :
    freq A = (resamplingLaw n {f | A f}).toReal := by
  letI : Nonempty (Fin n → Fin n) := ⟨id⟩
  rw [freq_card,resamplingLaw,PMF.toMeasure_uniformOfFintype_apply _
    (Set.toFinite _).measurableSet,ENNReal.toReal_div,ENNReal.toReal_natCast,
    ENNReal.toReal_natCast]
  rfl

/-- Markov on the actual finite draw. The measurable hull argument even
allows the event to be supplied as an arbitrary subset of the product. -/
lemma conditional_markov {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (A : Set (Ω × Pick n)) {δ : ℝ} (hd : 0 < δ) :
    μ {z | δ ≤ freq (fun f => (z,f) ∈ A)} ≤
      (μ.prod (resamplingLaw n)) A / ENNReal.ofReal δ := by
  let ν := resamplingLaw n
  letI : IsProbabilityMeasure ν := by unfold ν resamplingLaw; infer_instance
  let B := toMeasurable (μ.prod ν) A
  have hB : MeasurableSet B := measurableSet_toMeasurable _ _
  have sub : {z | δ ≤ freq (fun f => (z,f) ∈ A)} ⊆
      {z | ENNReal.ofReal δ ≤ ν (Prod.mk z ⁻¹' B)} := by
    intro z hz
    change δ ≤ freq (fun f => (z,f) ∈ A) at hz
    rw [freq_prob] at hz
    exact (ENNReal.ofReal_le_of_le_toReal hz).trans
      (measure_mono (preimage_mono (subset_toMeasurable (μ.prod ν) A)))
  have hh : (μ.prod ν) A = ∫⁻ z, ν (Prod.mk z ⁻¹' B) ∂μ := by
    rw [←Measure.prod_apply hB]
    exact (measure_toMeasurable (μ := μ.prod ν) A).symm
  refine (measure_mono sub).trans ?_
  apply (ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hd).ne')
    (.inl ENNReal.ofReal_ne_top)).2
  rw [mul_comm,hh]
  exact mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hB) _

section
variable [NeZero n] [NeZero p]

def outerLeak (S : Finset (Fin n)) (x : Rows n p) (s : ℝ) (f : Pick n) : Prop :=
  ¬ hits S f ∧ maximum .absolute (selected x f) ≤ s

def innerLeak (S : Finset (Fin n)) (x : Rows n p) (s : ℝ) (f g : Pick n) : Prop :=
  survives S f g ∧ s < maximum .absolute (selected (selected x f) g)

lemma rank_freq (x : Rows n p) : empiricalRank x =
    freq (fun f => maximum .absolute (selected x f) ≤ maximum .absolute x) := by
  unfold freq empiricalRank empirical
  congr 1

theorem compare_two_ranks (S : Finset (Fin n)) (x : Rows n p) (s δ : ℝ) (f : Pick n)
    (hs : 2*S.card ≤ n) (hd : 2*δ ≤ Real.exp (-2*(S.card:ℝ)))
    (h0 : maximum .absolute x ≤ s) (h1 : s < maximum .absolute (selected x f))
    (hm : ¬ hits S f) (ho : freq (outerLeak S x s) ≤ δ)
    (hi : freq (innerLeak S x s f) ≤ δ) :
    empiricalRank x ≤ empiricalRank (selected x f) := by
  have lo : empiricalRank x ≤ freq (hits S) + freq (outerLeak S x s) := by
    rw [rank_freq]
    exact freq_union fun g hg => or_iff_not_imp_left.mpr (fun h => ⟨h,hg.trans h0⟩)
  have up : freq (survives S f) ≤
      empiricalRank (selected x f) + freq (innerLeak S x s f) := by
    rw [rank_freq]
    exact freq_union fun g hg =>
      or_iff_not_imp_left.mpr (fun h => ⟨hg,h1.trans (lt_of_not_ge h)⟩)
  linarith [relabel_bound S hs f hm]

theorem rank_rejection (x : Rows n p) {a : ℝ} (ha : a ≤ 1) (h : ¬ prepivot x a) :
    a ≤ freq (fun f => empiricalRank (selected x f) < empiricalRank x) := by
  by_contra! hlt
  apply h
  refine accept_of_rank_comparison x ha (fun t ht => lt_of_le_of_lt ?_ hlt)
  change freq (fun f => selected x f ∈ {y | empiricalRank y ≤ t}) ≤ _
  exact freq_mono (fun f hf => lt_of_le_of_lt hf ht)
end
end SelfNormalized.PrepivotFailure
#print axioms SelfNormalized.PrepivotFailure.compare_two_ranks
#print axioms SelfNormalized.PrepivotFailure.conditional_markov
