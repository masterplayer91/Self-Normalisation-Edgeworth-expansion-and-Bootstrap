/-
  GAP 3 closed: the general kept set `kfSel c₀ c₁ x y = keepColumns c₀ y ∩ (data-unmarked columns)`.
  The columns that the rule keeps at the bootstrap sample `y = resample x w` but that are marked
  in the data are charged through `XDfun`, whose mean over data and weights is the
  two-centre joint-law deletion price (`discarded_double_winners6`).
-/
import SelfNormalized.Section814TwoCentre
import SelfNormalized.Section814E1G

section
open MeasureTheory ProbabilityTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves
open RetainedSieve Section811

/-- Columns not omitted by Debraj's rule at the data level. -/
def unmarkedSel {n p : ℕ} (c₁ : ℝ) (x : Rows n p) : Finset (Fin p) :=
  by classical exact univ.filter (fun j => x ∉ omittedColumn c₁ j)

/-- The general kept set used by the inner chain. -/
def kfSel {n p : ℕ} (c₀ c₁ : ℝ) (x : Rows n p) : Rows n p → Finset (Fin p) :=
  fun y => keepColumns c₀ y ∩ unmarkedSel c₁ x

theorem kfSel_sub {n p : ℕ} (c₀ c₁ : ℝ) (x y : Rows n p) : kfSel c₀ c₁ x y ⊆ keepColumns c₀ y :=
  inter_subset_left

/-- Weight-level majorant of the extra deletions. -/
def XDfun {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₁ : ℝ) (x : Rows n p) (s : ℝ) (w : Vec n) : ℝ :=
  ∑ j : Fin p, (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) x *
    (sample ν n).real {w' | s < column (resample (resample x w) w') j}

theorem XDfun_nonneg {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₁ : ℝ) (x : Rows n p) (s : ℝ) (w : Vec n) :
    0 ≤ XDfun ν c₁ x s w :=
  sum_nonneg fun _ _ => mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _) measureReal_nonneg

theorem XDfun_le_card {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₁ : ℝ) (x : Rows n p) (s : ℝ) (w : Vec n) :
    XDfun ν c₁ x s w ≤ p := by
  unfold XDfun
  calc _ ≤ ∑ _j : Fin p, (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        have h1 : (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
          by_cases h : x ∈ omittedColumn c₁ j
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_not_mem h]
        have h0 : 0 ≤ (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) x :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have hp : (sample ν n).real {w' | s < column (resample (resample x w) w') j} ≤ 1 :=
          measureReal_le_one
        have hp0 := (measureReal_nonneg : 0 ≤ (sample ν n).real
          {w' | s < column (resample (resample x w) w') j})
        nlinarith
    _ = p := by simp

set_option maxHeartbeats 1000000 in
/-- Joint measurability in (data, weights). -/
theorem XDfun_measurable2 {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₁ s : ℝ) :
    Measurable (fun z : Rows n p × Vec n => XDfun ν c₁ z.1 s z.2) := by
  unfold XDfun
  refine Finset.measurable_sum _ fun j _ => ?_
  have hi : Measurable (fun z : Rows n p × Vec n =>
      (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1) :=
    (measurable_const.indicator (omittedColumn_measurable c₁ j)).comp measurable_fst
  have hc : Measurable (fun z : Rows n p => column z j) := by unfold column; fun_prop
  have m : Measurable (fun z : (Rows n p × Vec n) × Vec n => resample (resample z.1.1 z.1.2) z.2) := by
    unfold resample; fun_prop
  have hP : Measurable (fun z : Rows n p × Vec n =>
      (sample ν n).real {w' | s < column (resample (resample z.1 z.2) w') j}) :=
    (measurable_measure_prodMk_left (ν := sample ν n)
      (measurableSet_lt measurable_const (hc.comp m))).ennreal_toReal
  exact hi.mul hP

theorem XDfun_measurable {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₁ : ℝ) (x : Rows n p) (s : ℝ) :
    Measurable (XDfun ν c₁ x s) := by
  have h := (XDfun_measurable2 (n := n) (p := p) ν c₁ s).comp
    (f := fun w : Vec n => ((x, w) : Rows n p × Vec n)) (by fun_prop)
  exact h

theorem XDfun_integrable {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₁ : ℝ) (x : Rows n p) (s : ℝ) :
    Integrable (XDfun ν c₁ x s) (sample ν n) := by
  refine (integrable_const (p : ℝ)).mono' (XDfun_measurable ν c₁ x s).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (XDfun_nonneg ν c₁ x s w)]
  exact XDfun_le_card ν c₁ x s w

/-- The extra deletions of the general kept set are dominated by `XDfun`. -/
theorem extraDel_le_XD {n p : ℕ} (ν : ProbabilityMeasure ℝ) (c₀ c₁ : ℝ) (x : Rows n p) (s : ℝ)
    (w : Vec n) :
    extraDel ν c₀ (kfSel c₀ c₁ x) (resample x w) s ≤ XDfun ν c₁ x s w := by
  classical
  unfold extraDel XDfun
  set y := resample x w
  have hsub : keepColumns c₀ y \ kfSel c₀ c₁ x y ⊆ univ.filter (fun j => x ∈ omittedColumn c₁ j) := by
    intro j hj
    rw [mem_sdiff] at hj
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    by_contra h
    exact hj.2 (mem_inter.mpr ⟨hj.1, by simp [unmarkedSel, h]⟩)
  calc _ ≤ ∑ j ∈ univ.filter (fun j => x ∈ omittedColumn c₁ j),
        (sample ν n).real {w' | s < column (resample y w') j} :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => measureReal_nonneg
    _ = ∑ j : Fin p, (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) x *
          (sample ν n).real {w' | s < column (resample y w') j} := by
        rw [sum_filter]; refine sum_congr rfl fun j _ => ?_
        by_cases h : x ∈ omittedColumn c₁ j
        · simp [h, Set.indicator_of_mem h]
        · simp [h, Set.indicator_of_not_mem h]

private theorem prodReal_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {B : Set (α × β)} (h : MeasurableSet B) :
    (μ.prod ν).real B = ∫ x, ν.real ((fun y => (x,y)) ⁻¹' B) ∂μ := by
  simp only [measureReal_def]
  rw [Measure.prod_apply h]
  exact (integral_toReal (measurable_measure_prodMk_left h).aemeasurable
      (ae_of_all _ (fun x => measure_lt_top ν _))).symm

/-- **Mean of the extra deletions** over data and weights: the two-centre deletion price. -/
theorem XD_mean_le {n p : ℕ} [NeZero n] [NeZero p] (P : ProbabilityMeasure (Vec p))
    (ν : ProbabilityMeasure ℝ) {M κ K M₆ c₁ : ℝ} (data : Section811.dataClass6 P M κ K M₆)
    (cp : 0 < c₁) (cu : c₁ ≤ 1/2) (ru : rate n p ≤ 1) {s : ℝ} (hs : 0 ≤ s) :
    ∫ x, (∫ w, XDfun ν c₁ x s w ∂(sample ν n)) ∂(sample P n) ≤
      price6 n p M₆ c₁ * ∑ j : Fin p, affine2LeaveTwoTail (tripleLaw P ν) n
        (fun z => z.2 * (z.1.2 * z.1.1 j)) (fun z => z.2 * z.1.2) Prod.snd (s ^ 2) := by
  have hF : Integrable (fun z : Rows n p × Vec n => XDfun ν c₁ z.1 s z.2)
      ((sample P n).prod (sample ν n)) := by
    refine (integrable_const (p : ℝ)).mono' (XDfun_measurable2 ν c₁ s).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (XDfun_nonneg ν c₁ z.1 s z.2)]
    exact XDfun_le_card ν c₁ z.1 s z.2
  rw [← integral_prod _ hF]
  have one (j : Fin p) :
      ∫ z, (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1 *
          (sample ν n).real {w' | s < column (resample (resample z.1 z.2) w') j}
          ∂((sample P n).prod (sample ν n)) ≤
        price6 n p M₆ c₁ * affine2LeaveTwoTail (tripleLaw P ν) n
          (fun z => z.2 * (z.1.2 * z.1.1 j)) (fun z => z.2 * z.1.2) Prod.snd (s ^ 2) := by
    have hcj : Measurable (fun z : Rows n p => column z j) := by unfold column; fun_prop
    have m : Measurable (fun z : (Rows n p × Vec n) × Vec n =>
        resample (resample z.1.1 z.1.2) z.2) := by unfold resample; fun_prop
    let S : Set ((Rows n p × Vec n) × Vec n) :=
      {z | z.1.1 ∈ omittedColumn c₁ j ∧ s < column (resample (resample z.1.1 z.1.2) z.2) j}
    have hS : MeasurableSet S :=
      ((omittedColumn_measurable c₁ j).preimage (measurable_fst.comp measurable_fst)).inter
        (measurableSet_lt measurable_const (hcj.comp m))
    have e : ∫ z, (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1 *
          (sample ν n).real {w' | s < column (resample (resample z.1 z.2) w') j}
          ∂((sample P n).prod (sample ν n)) =
        (((sample P n).prod (sample ν n)).prod (sample ν n)).real S := by
      rw [prodReal_left _ _ hS]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      by_cases h : z.1 ∈ omittedColumn c₁ j
      · simp only [Set.indicator_of_mem h, one_mul, S]; congr 1; ext w'; simp [h]
      · simp only [Set.indicator_of_not_mem h, zero_mul, S]
        have : (fun y => (z, y)) ⁻¹' {z : (Rows n p × Vec n) × Vec n | z.1.1 ∈ omittedColumn c₁ j ∧
            s < column (resample (resample z.1.1 z.1.2) z.2) j} = ∅ := by
          ext w'; simp [h]
        rw [this]; simp
    rw [e]
    refine le_trans (measureReal_mono ?_) (discarded_double_winners6 P ν data cp cu ru (s ^ 2) j)
    rintro z ⟨h1, h2⟩
    exact ⟨h1, pow_le_pow_left₀ hs h2.le 2⟩
  have eqs : (fun z : Rows n p × Vec n => XDfun ν c₁ z.1 s z.2) = fun z => ∑ j : Fin p,
      (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1 *
        (sample ν n).real {w' | s < column (resample (resample z.1 z.2) w') j} := rfl
  rw [eqs, integral_finset_sum, mul_sum]
  · exact sum_le_sum fun j _ => one j
  · intro j _
    refine (integrable_const (1 : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · have hi : Measurable (fun z : Rows n p × Vec n =>
          (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1) :=
        (measurable_const.indicator (omittedColumn_measurable c₁ j)).comp measurable_fst
      have hcj : Measurable (fun z : Rows n p => column z j) := by unfold column; fun_prop
      have m : Measurable (fun z : (Rows n p × Vec n) × Vec n =>
          resample (resample z.1.1 z.1.2) z.2) := by unfold resample; fun_prop
      exact (hi.mul (measurable_measure_prodMk_left (ν := sample ν n)
        (measurableSet_lt measurable_const (hcj.comp m))).ennreal_toReal).aestronglyMeasurable
    · have h1 : (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1 ≤ 1 := by
        by_cases h : z.1 ∈ omittedColumn c₁ j
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_not_mem h]
      have h0 : 0 ≤ (omittedColumn c₁ j).indicator (fun _ => (1 : ℝ)) z.1 :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) _
      have hp : (sample ν n).real {w' | s < column (resample (resample z.1 z.2) w') j} ≤ 1 :=
        measureReal_le_one
      have hp0 := (measureReal_nonneg : 0 ≤ (sample ν n).real
        {w' | s < column (resample (resample z.1 z.2) w') j})
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h0 hp0)]
      nlinarith

end OrdinaryWildThreeHalves
end
end
