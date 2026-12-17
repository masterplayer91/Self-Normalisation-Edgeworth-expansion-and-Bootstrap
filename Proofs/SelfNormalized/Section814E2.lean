/-
  The deletion width `E₂`, uniform in the level: for every level `s ≥ s₀` the deletion cost is at
  most `delW ν x c s₀ w = Σ_j 1[resample x w omits j] · P_{w'}(s₀ < column(resample (resample x w) w') j)`.
  It is measurable, bounded by `p`, and its mean is at most `Σ_j P_w(resample x w omits j)`.
-/
import SelfNormalized.Section814E1
import SelfNormalized.Section812Deletion

open Real MeasureTheory ProbabilityTheory Set Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
open RetainedSieve WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly

/-- The deletion width at the lowest level `s₀`. -/
def delW {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) (w : Vec n) : ℝ :=
  ∑ j, (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) *
    (sample ν n).real {w' | s₀ < column (resample (resample x w) w') j}

theorem delW_eq {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) (w : Vec n) :
    delW ν x c s₀ w = ∑ j ∈ Finset.univ.filter (fun j => j ∉ keepColumns c (resample x w)),
      (sample ν n).real {w' | s₀ < column (resample (resample x w) w') j} := by
  classical
  unfold delW
  rw [Finset.sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : resample x w ∈ omittedColumn c j
  · have : j ∉ keepColumns c (resample x w) := by
      simp [keepColumns, h]
    simp [Set.indicator_of_mem h, this]
  · have : j ∈ keepColumns c (resample x w) := by
      simp [keepColumns, h]
    simp [Set.indicator_of_not_mem h, this]

theorem delW_nonneg {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) (w : Vec n) :
    0 ≤ delW ν x c s₀ w := by
  rw [delW_eq]; exact sum_nonneg fun _ _ => measureReal_nonneg

theorem delW_le_card {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) (w : Vec n) :
    delW ν x c s₀ w ≤ p := by
  unfold delW
  calc _ ≤ ∑ _j : Fin p, (1 : ℝ) := by
        refine sum_le_sum fun j _ => ?_
        have h1 : (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) ≤ 1 := by
          by_cases h : resample x w ∈ omittedColumn c j
          · simp [Set.indicator_of_mem h]
          · simp [Set.indicator_of_not_mem h]
        have h0 : 0 ≤ (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        have hp : (sample ν n).real {w' | s₀ < column (resample (resample x w) w') j} ≤ 1 :=
          measureReal_le_one
        have hp0 := (measureReal_nonneg : 0 ≤ (sample ν n).real
          {w' | s₀ < column (resample (resample x w) w') j})
        nlinarith
    _ = p := by simp

theorem delW_measurable {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) :
    Measurable (delW ν x c s₀) := by
  unfold delW
  refine Finset.measurable_sum _ fun j _ => ?_
  have hr : Measurable (fun w : Vec n => resample x w) := by unfold resample; fun_prop
  have hi : Measurable (fun w : Vec n =>
      (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)) :=
    (measurable_const.indicator (omittedColumn_measurable c j)).comp hr
  have hc : Measurable (fun z : Rows n p => column z j) := by unfold column; fun_prop
  have m : Measurable (fun z : Vec n × Vec n => resample (resample x z.1) z.2) := by
    unfold resample; fun_prop
  have hP : Measurable (fun w : Vec n =>
      (sample ν n).real {w' | s₀ < column (resample (resample x w) w') j}) :=
    (measurable_measure_prodMk_left (ν := sample ν n)
      (measurableSet_lt measurable_const (hc.comp m))).ennreal_toReal
  exact hi.mul hP

theorem delW_integrable {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) :
    Integrable (delW ν x c s₀) (sample ν n) := by
  refine (integrable_const (p : ℝ)).mono' (delW_measurable ν x c s₀).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (delW_nonneg ν x c s₀ w)]
  exact delW_le_card ν x c s₀ w

/-- **Deletion at every level above `s₀`.** -/
theorem deletion_delW {n p : ℕ} [NeZero p] (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ)
    (w : Vec n) {s : ℝ} (hs : s₀ ≤ s) :
    |retainedFitCDF ν c (resample x w) s - fitCDF ν (resample x w) s| ≤ delW ν x c s₀ w := by
  refine (deletion_le ν c (resample x w) s).trans ?_
  rw [delW_eq]
  refine sum_le_sum fun j _ => measureReal_mono ?_
  intro w' hw'
  simp only [Set.mem_setOf_eq] at hw' ⊢
  linarith

/-- **Mean of the deletion width.** -/
theorem delW_mean {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ : ℝ) :
    ∫ w, delW ν x c s₀ w ∂(sample ν n) ≤
      ∑ j, (sample ν n).real {w | resample x w ∈ omittedColumn c j} := by
  have hr : Measurable (fun w : Vec n => resample x w) := by unfold resample; fun_prop
  have hle : ∀ w, delW ν x c s₀ w ≤
      ∑ j, (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) := by
    intro w
    unfold delW
    refine sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    have hp : (sample ν n).real {w' | s₀ < column (resample (resample x w) w') j} ≤ 1 :=
      measureReal_le_one
    nlinarith
  have hi : ∀ j, Integrable (fun w : Vec n =>
      (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)) (sample ν n) := by
    intro j
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator (omittedColumn_measurable c j)).comp hr).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun w => ?_
    by_cases h : resample x w ∈ omittedColumn c j
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_not_mem h]
  calc ∫ w, delW ν x c s₀ w ∂(sample ν n)
      ≤ ∫ w, ∑ j, (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) ∂(sample ν n) :=
        integral_mono (delW_integrable ν x c s₀) (integrable_finset_sum _ fun j _ => hi j) hle
    _ = ∑ j, ∫ w, (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) ∂(sample ν n) :=
        integral_finset_sum _ fun j _ => hi j
    _ = ∑ j, (sample ν n).real {w | resample x w ∈ omittedColumn c j} := by
        refine sum_congr rfl fun j _ => ?_
        have : (fun w : Vec n => (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)) =
            ((fun w : Vec n => resample x w) ⁻¹' omittedColumn c j).indicator (fun _ => (1 : ℝ)) := by
          funext w; by_cases h : resample x w ∈ omittedColumn c j
          · simp [Set.indicator_of_mem h, h]
          · simp [Set.indicator_of_not_mem h, h]
        rw [this, integral_indicator ((omittedColumn_measurable c j).preimage hr),
          setIntegral_const, smul_eq_mul, mul_one]
        rfl

/-- **Mean of the deletion width with a uniform column tail** `G`: `∫ delW ≤ G · Σ_j P_w(omit j)`. -/
theorem delW_mean_tail {n p : ℕ} (ν : ProbabilityMeasure ℝ) (x : Rows n p) (c s₀ G : ℝ)
    (hG : ∀ (y : Rows n p) j, (sample ν n).real {w' | s₀ < column (resample y w') j} ≤ G) :
    ∫ w, delW ν x c s₀ w ∂(sample ν n) ≤
      G * ∑ j, (sample ν n).real {w | resample x w ∈ omittedColumn c j} := by
  have hr : Measurable (fun w : Vec n => resample x w) := by unfold resample; fun_prop
  have hi : ∀ j, Integrable (fun w : Vec n =>
      (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)) (sample ν n) := by
    intro j
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_const.indicator (omittedColumn_measurable c j)).comp hr).aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun w => ?_
    by_cases h : resample x w ∈ omittedColumn c j
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_not_mem h]
  have hle : ∀ w, delW ν x c s₀ w ≤
      ∑ j, G * (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) := by
    intro w
    unfold delW
    refine sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w) :=
      Set.indicator_nonneg (fun _ _ => zero_le_one) _
    rw [mul_comm G]
    exact mul_le_mul_of_nonneg_left (hG _ j) h0
  calc ∫ w, delW ν x c s₀ w ∂(sample ν n)
      ≤ ∫ w, ∑ j, G * (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)
          ∂(sample ν n) :=
        integral_mono (delW_integrable ν x c s₀)
          (integrable_finset_sum _ fun j _ => (hi j).const_mul G) hle
    _ = ∑ j, G * ∫ w, (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)
          ∂(sample ν n) := by
        rw [integral_finset_sum _ fun j _ => (hi j).const_mul G]
        exact sum_congr rfl fun j _ => integral_const_mul _ _
    _ = G * ∑ j, (sample ν n).real {w | resample x w ∈ omittedColumn c j} := by
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        congr 1
        have : (fun w : Vec n => (omittedColumn c j).indicator (fun _ => (1 : ℝ)) (resample x w)) =
            ((fun w : Vec n => resample x w) ⁻¹' omittedColumn c j).indicator (fun _ => (1 : ℝ)) := by
          funext w; by_cases h : resample x w ∈ omittedColumn c j
          · simp [Set.indicator_of_mem h, h]
          · simp [Set.indicator_of_not_mem h, h]
        rw [this, integral_indicator ((omittedColumn_measurable c j).preimage hr),
          setIntegral_const, smul_eq_mul, mul_one]
        rfl

namespace RetainedFactory

variable {n m : ℕ} {ν : ProbabilityMeasure ℝ} {d : ℕ} {x : Rows n (m + 1)} {t : ℝ} {k : ℕ}
  {A B₀ κX κY : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {lam c κE κH : ℝ} {bad : Set (Vec n)}
  {Rs : ℝ}

theorem E₁_nonneg (F : RetainedFactory ν d x t k A B₀ κX κY lam c κE κH bad Rs) {h₀ f₀ : ℝ}
    (hf : 0 < f₀) (lin E₂ : Vec n → ℝ) (hL₀ : 0 ≤ F.L₀) (hXs : 0 ≤ F.Xs) (hPe : 0 ≤ F.Pe)
    (hR₀ : 0 ≤ F.R₀) (hE₂ : ∀ w, 0 ≤ E₂ w) (w : Vec n) : 0 ≤ F.E₁ h₀ f₀ lin E₂ w := by
  unfold E₁
  have := F.hIL w; have := F.hK₀; have := F.hic₀; have := hE₂ w
  have : 0 ≤ 2 * E₂ w / f₀ := div_nonneg (by linarith) hf.le
  positivity

theorem E₁_integrable (F : RetainedFactory ν d x t k A B₀ κX κY lam c κE κH bad Rs) {h₀ f₀ : ℝ}
    (lin E₂ : Vec n → ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |h₀ + lin w|) (sample ν n)) (hE₂ : Integrable E₂ (sample ν n)) :
    Integrable (F.E₁ h₀ f₀ lin E₂) (sample ν n) := by
  unfold E₁
  refine Integrable.const_mul ?_ 2
  refine (((integrable_const _).add (hIL.const_mul _))).add ?_
  exact (hlin.add ((hE₂.const_mul 2).div_const f₀)).const_mul _

/-- **Mean of `E₁`.** -/
theorem E₁_mean (F : RetainedFactory ν d x t k A B₀ κX κY lam c κE κH bad Rs) {h₀ f₀ : ℝ}
    (lin E₂ : Vec n → ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |h₀ + lin w|) (sample ν n)) (hE₂ : Integrable E₂ (sample ν n)) :
    ∫ w, F.E₁ h₀ f₀ lin E₂ w ∂(sample ν n) =
      2 * (F.Xs + F.Pe + F.K₀ * F.ic₀ ^ 2 +
        (|gt lam B₀ t| + F.K₀ * F.R₀) * ∫ w, F.IL w ∂(sample ν n) +
        (F.L₀ + F.K₀ * F.ic₀) * ((∫ w, |h₀ + lin w| ∂(sample ν n)) +
          2 * (∫ w, E₂ w ∂(sample ν n)) / f₀)) := by
  unfold E₁
  rw [integral_const_mul, integral_add, integral_add, integral_const, integral_const_mul,
    integral_const_mul, integral_add, integral_div, integral_const_mul]
  · simp [measureReal_univ_eq_one]
  · exact hlin
  · exact (hE₂.const_mul 2).div_const f₀
  · exact integrable_const _
  · exact hIL.const_mul _
  · exact (integrable_const _).add (hIL.const_mul _)
  · exact (hlin.add ((hE₂.const_mul 2).div_const f₀)).const_mul _

/-- **The `deletion` field** with `E₂ = delW ν x c (t - Rs)`, at both levels of `InnerLinData`. -/
theorem deletion_field (F : RetainedFactory ν d x t k A B₀ κX κY lam c κE κH bad Rs) {f₀ : ℝ}
    (hf : 0 < f₀) (h₀ : ℝ) (lin E₁ : Vec n → ℝ) (hE : ∀ w ∉ bad, 0 ≤ E₁ w)
    (hrange : ∀ w ∉ bad, |h₀ + lin w| +
      2 * (E₁ w + delW ν x c (t - Rs) w) / f₀ ≤ Rs) :
    ∀ w ∉ bad, ∀ s ∈ ({t - (h₀ + lin w) + 2 * (E₁ w + delW ν x c (t - Rs) w) / f₀,
      t - (h₀ + lin w) - 2 * (E₁ w + delW ν x c (t - Rs) w) / f₀} : Set ℝ),
    |retainedFitCDF ν c (resample x w) s - fitCDF ν (resample x w) s| ≤
      delW ν x c (t - Rs) w := by
  intro w hw s hs
  have h0 : 0 ≤ E₁ w + delW ν x c (t - Rs) w := add_nonneg (hE w hw) (delW_nonneg _ _ _ _ _)
  have hd := (level_dist h0 hf hs).trans (hrange w hw)
  refine deletion_delW ν x c (t - Rs) w ?_
  have := (abs_le.mp hd).1
  linarith

/-- **The crossing integrals** of `inner_crossing_full` for `E₁` from a factory and `E₂ = delW`. -/
theorem crossing_means (F : RetainedFactory ν d x t k A B₀ κX κY lam c κE κH bad Rs) {h₀ f₀ : ℝ}
    (hf : 0 < f₀) (lin : Vec n → ℝ) (hIL : Integrable F.IL (sample ν n))
    (hlin : Integrable (fun w => |h₀ + lin w|) (sample ν n)) {ILm linm : ℝ}
    (hILm : ∫ w, F.IL w ∂(sample ν n) ≤ ILm) (hlinm : ∫ w, |h₀ + lin w| ∂(sample ν n) ≤ linm)
    (hR₀ : 0 ≤ F.R₀) (hL₀ : 0 ≤ F.L₀) {Dm : ℝ}
    (hD : ∫ w, delW ν x c (t - Rs) w ∂(sample ν n) ≤ Dm) :
    (∫ w, 2 * (2 * F.E₁ h₀ f₀ lin (delW ν x c (t - Rs)) w / f₀) ∂(sample ν n)) +
        ∫ w, 2 * (2 * delW ν x c (t - Rs) w / f₀) ∂(sample ν n) ≤
      4 / f₀ * (2 * (F.Xs + F.Pe + F.K₀ * F.ic₀ ^ 2 + (|gt lam B₀ t| + F.K₀ * F.R₀) * ILm +
          (F.L₀ + F.K₀ * F.ic₀) * (linm + 2 * Dm / f₀)) + Dm) := by
  have hE₂ := delW_integrable ν x c (t - Rs)
  have hE₁ := F.E₁_integrable (h₀ := h₀) (f₀ := f₀) lin _ hIL hlin hE₂
  have e1 : ∫ w, 2 * (2 * F.E₁ h₀ f₀ lin (delW ν x c (t - Rs)) w / f₀) ∂(sample ν n) =
      4 / f₀ * ∫ w, F.E₁ h₀ f₀ lin (delW ν x c (t - Rs)) w ∂(sample ν n) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  have e2 : ∫ w, 2 * (2 * delW ν x c (t - Rs) w / f₀) ∂(sample ν n) =
      4 / f₀ * ∫ w, delW ν x c (t - Rs) w ∂(sample ν n) := by
    rw [← integral_const_mul]; congr 1; funext w; ring
  rw [e1, e2, F.E₁_mean lin _ hIL hlin hE₂, ← mul_add]
  have hq : 0 < 4 / f₀ := by positivity
  apply mul_le_mul_of_nonneg_left _ hq.le
  have ha : 0 ≤ F.L₀ + F.K₀ * F.ic₀ := add_nonneg hL₀ (mul_nonneg F.hK₀ F.hic₀)
  have hG : 0 ≤ |gt lam B₀ t| + F.K₀ * F.R₀ := add_nonneg (abs_nonneg _) (mul_nonneg F.hK₀ hR₀)
  have t1 := mul_le_mul_of_nonneg_left hILm hG
  have t2 : 2 * (∫ w, delW ν x c (t - Rs) w ∂(sample ν n)) / f₀ ≤ 2 * Dm / f₀ :=
    div_le_div_of_nonneg_right (by linarith) hf.le
  have t3 := mul_le_mul_of_nonneg_left (add_le_add hlinm t2) ha
  linarith

end RetainedFactory

end Section811
end OrdinaryWildThreeHalves
