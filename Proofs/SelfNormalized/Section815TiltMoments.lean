import SelfNormalized.Section815ShiftPrice

open MeasureTheory ProbabilityTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves
namespace Section813

variable {n : ℕ} {α : Type*} [MeasurableSpace α]

/-! ### Product-law moments over a general row space (copies of the RowQuad lemmas) -/

theorem pi_prod_integral_famG (m : Fin n → Measure α) [∀ i, IsProbabilityMeasure (m i)]
    (F : Fin n → α → ℝ) :
    ∫ w, ∏ j, F j (w j) ∂Measure.pi m = ∏ j, ∫ y, F j y ∂m j := by
  let ms : ∀ _ : Fin n, MeasureSpace α := fun j => ⟨m j⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => α) F ms
    (fun j => inferInstanceAs (SigmaFinite (m j)))

theorem pi_coord_integralG (m : Fin n → Measure α) [∀ i, IsProbabilityMeasure (m i)] (i : Fin n)
    (f : α → ℝ) : ∫ w, f (w i) ∂Measure.pi m = ∫ y, f y ∂m i := by
  have h := pi_prod_integral_famG m (fun j y => if j = i then f y else 1)
  have e1 : (fun w : (Fin n → α) => ∏ j, (if j = i then f (w j) else 1)) = fun w => f (w i) := by
    funext w; rw [prod_ite_eq']; simp
  have e2 : ∏ j, ∫ y, (if j = i then f y else 1) ∂m j = ∫ y, f y ∂m i := by
    rw [show (fun j => ∫ y, (if j = i then f y else 1) ∂m j) =
        fun j => if j = i then ∫ y, f y ∂m i else 1 from funext fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]]
    rw [prod_ite_eq']; simp
  rw [← e2, ← h, e1]

theorem pi_pair_integralG (m : Fin n → Measure α) [∀ i, IsProbabilityMeasure (m i)] {i l : Fin n}
    (hil : i ≠ l) (f g : α → ℝ) :
    ∫ w, f (w i) * g (w l) ∂Measure.pi m = (∫ y, f y ∂m i) * ∫ y, g y ∂m l := by
  have h := pi_prod_integral_famG m
    (fun j y => (if j = i then f y else 1) * (if j = l then g y else 1))
  have e1 : (fun w : (Fin n → α) => ∏ j, ((if j = i then f (w j) else 1) * (if j = l then g (w j) else 1))) =
      fun w => f (w i) * g (w l) := by
    funext w; rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']; simp
  have e2 : ∏ j, ∫ y, ((if j = i then f y else 1) * (if j = l then g y else 1)) ∂m j =
      (∫ y, f y ∂m i) * ∫ y, g y ∂m l := by
    rw [show (fun j => ∫ y, ((if j = i then f y else 1) * (if j = l then g y else 1)) ∂m j) =
        fun j => (if j = i then ∫ y, f y ∂m i else 1) * (if j = l then ∫ y, g y ∂m l else 1) from
        funext fun j => by
          by_cases hj : j = i
          · subst hj; simp [hil]
          · by_cases hl : j = l
            · subst hl; simp [hj]
            · simp [hj, hl]]
    rw [prod_mul_distrib, prod_ite_eq', prod_ite_eq']; simp
  rw [← e2, ← h, e1]

theorem pi_map_evalG (m : Fin n → Measure α) [∀ i, IsProbabilityMeasure (m i)] (i : Fin n) :
    (Measure.pi m).map (fun w => w i) = m i := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  have e : (fun w : (Fin n → α) => w i) ⁻¹' S = Set.univ.pi (fun j => if j = i then S else Set.univ) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies]
    constructor
    · intro h j; by_cases hj : j = i
      · subst hj; simpa using h
      · simp [hj]
    · intro h; simpa using h i
  rw [e, Measure.pi_pi, prod_eq_single i]
  · simp
  · intro j _ hj; simp [hj]
  · simp

theorem pi_coord_integrableG (m : Fin n → Measure α) [∀ i, IsProbabilityMeasure (m i)] (i : Fin n)
    {f : α → ℝ} (hf : Integrable f (m i)) : Integrable (fun w : (Fin n → α) => f (w i)) (Measure.pi m) := by
  rw [← pi_map_evalG m i] at hf
  exact hf.comp_measurable (measurable_pi_apply i)

/-- **Second moment of a coordinate sum under a product law.** -/
theorem pi_sq_sum_leG (m : Fin n → Measure α) [∀ i, IsProbabilityMeasure (m i)] (J : Finset (Fin n))
    (f : Fin n → α → ℝ) (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i, Integrable (f i) (m i)) (hf2 : ∀ i, Integrable (fun y => f i y ^ 2) (m i)) :
    ∫ w, (∑ i ∈ J, f i (w i)) ^ 2 ∂Measure.pi m ≤
      ∑ i ∈ J, ∫ y, f i y ^ 2 ∂m i + (∑ i ∈ J, ∫ y, f i y ∂m i) ^ 2 := by
  have hX2 : ∀ i, Integrable (fun w : (Fin n → α) => f i (w i) ^ 2) (Measure.pi m) :=
    fun i => pi_coord_integrableG m i (hf2 i)
  have hXX : ∀ i l, Integrable (fun w : (Fin n → α) => f i (w i) * f l (w l)) (Measure.pi m) := fun i l => by
    refine ((hX2 i).add (hX2 l)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (((hfm i).comp (measurable_pi_apply i)).mul
        ((hfm l).comp (measurable_pi_apply l))).aestronglyMeasurable
    · simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f i (w i)| - |f l (w l)|), sq_abs (f i (w i)), sq_abs (f l (w l))]
  have e : (fun w : (Fin n → α) => (∑ i ∈ J, f i (w i)) ^ 2) =
      fun w => ∑ i ∈ J, ∑ l ∈ J, f i (w i) * f l (w l) := by
    funext w; rw [sq, sum_mul_sum]
  rw [e, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ => hXX i l]
  simp_rw [integral_finset_sum _ fun l _ => hXX _ l]
  have hpair : ∀ i l, ∫ w, f i (w i) * f l (w l) ∂Measure.pi m =
      if i = l then ∫ y, f i y ^ 2 ∂m i else (∫ y, f i y ∂m i) * ∫ y, f l y ∂m l := fun i l => by
    split_ifs with h
    · subst h
      rw [← pi_coord_integralG m i (fun y => f i y ^ 2)]
      congr 1; funext w; ring
    · exact pi_pair_integralG m h (f i) (f l)
  simp_rw [hpair]
  have hsplit : ∀ i ∈ J, ∑ l ∈ J, (if i = l then ∫ y, f i y ^ 2 ∂m i else
      (∫ y, f i y ∂m i) * ∫ y, f l y ∂m l) =
      (∫ y, f i y ^ 2 ∂m i - (∫ y, f i y ∂m i) ^ 2) +
        (∫ y, f i y ∂m i) * ∑ l ∈ J, ∫ y, f l y ∂m l := fun i hi => by
    rw [mul_sum]
    rw [← sum_erase_add _ _ hi, ← sum_erase_add (J) (fun l => (∫ y, f i y ∂m i) * ∫ y, f l y ∂m l) hi]
    rw [if_pos rfl]
    have : ∑ l ∈ J.erase i, (if i = l then ∫ y, f i y ^ 2 ∂m i else
        (∫ y, f i y ∂m i) * ∫ y, f l y ∂m l) =
        ∑ l ∈ J.erase i, (∫ y, f i y ∂m i) * ∫ y, f l y ∂m l :=
      sum_congr rfl fun l hl => by rw [if_neg (Ne.symm (ne_of_mem_erase hl))]
    rw [this]; ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← sum_mul, sq]
  have hv : ∀ i ∈ J, ∫ y, f i y ^ 2 ∂m i - (∫ y, f i y ∂m i) ^ 2 ≤ ∫ y, f i y ^ 2 ∂m i :=
    fun i _ => by nlinarith [sq_nonneg (∫ y, f i y ∂m i)]
  linarith [sum_le_sum hv]

/-! ### Moments under a bounded tilt -/

theorem tilt_Z_bounds (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (gm : Measurable g)
    {L : ℝ} (hg : ∀ x, |g x| ≤ L) :
    Integrable (fun x => exp (g x)) μ ∧ exp (-L) ≤ ∫ x, exp (g x) ∂μ ∧
      |1 - ∫ x, exp (g x) ∂μ| ≤ exp L * ∫ x, |g x| ∂μ := by
  have hexpb : ∀ x, exp (g x) ≤ exp L := fun x => exp_le_exp.mpr ((le_abs_self _).trans (hg x))
  have hei : Integrable (fun x => exp (g x)) μ :=
    Integrable.mono' (integrable_const (exp L)) gm.exp.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]; exact hexpb x)
  have hgi : Integrable (fun x => |g x|) μ :=
    Integrable.mono' (integrable_const L) gm.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hg x)
  refine ⟨hei, ?_, ?_⟩
  · have : ∫ _x, exp (-L) ∂μ ≤ ∫ x, exp (g x) ∂μ := integral_mono (integrable_const _) hei
      fun x => exp_le_exp.mpr (by have := abs_le.mp (hg x); linarith)
    simpa using this
  · have : 1 - ∫ x, exp (g x) ∂μ = ∫ x, (1 - exp (g x)) ∂μ := by
      rw [integral_sub (integrable_const 1) hei]; simp
    rw [this]
    calc |∫ x, (1 - exp (g x)) ∂μ| ≤ ∫ x, |1 - exp (g x)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ x, exp L * |g x| ∂μ := by
          refine integral_mono ((integrable_const 1).sub hei).abs (hgi.const_mul _) fun x => ?_
          rw [abs_sub_comm]
          calc |exp (g x) - 1| ≤ exp |g x| * |g x| := abs_exp_sub_one_le_mul _
            _ ≤ exp L * |g x| := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hg x)) (abs_nonneg _)
      _ = _ := MeasureTheory.integral_const_mul _ _

/-- Pointwise likelihood-ratio deviation of a bounded tilt. -/
theorem tilt_ratio_dev (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (gm : Measurable g)
    {L : ℝ} (hg : ∀ x, |g x| ≤ L) (x : α) :
    |exp (g x) / (∫ y, exp (g y) ∂μ) - 1| ≤ exp (2 * L) * (|g x| + ∫ y, |g y| ∂μ) := by
  obtain ⟨hei, hZ, h1Z⟩ := tilt_Z_bounds μ gm hg
  set Z := ∫ y, exp (g y) ∂μ
  have hZ0 : 0 < Z := (exp_pos _).trans_le hZ
  rw [show exp (g x) / Z - 1 = ((exp (g x) - 1) + (1 - Z)) / Z by field_simp, abs_div,
    abs_of_pos hZ0, div_le_iff₀ hZ0]
  have h1 := abs_add (exp (g x) - 1) (1 - Z)
  have h2 : 1 ≤ exp L * Z := by
    calc (1:ℝ) = exp L * exp (-L) := by rw [← exp_add]; simp
      _ ≤ exp L * Z := mul_le_mul_of_nonneg_left hZ (exp_pos _).le
  have h4 : |exp (g x) - 1| ≤ exp L * |g x| := (abs_exp_sub_one_le_mul (g x)).trans
    (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (hg x)) (abs_nonneg _))
  have hgi : 0 ≤ ∫ y, |g y| ∂μ := integral_nonneg fun _ => abs_nonneg _
  have h5 : |exp (g x) - 1| + |1 - Z| ≤ exp L * (|g x| + ∫ y, |g y| ∂μ) := by nlinarith
  have h6 : exp (2 * L) = exp L * exp L := by rw [← exp_add]; ring_nf
  have h7 : 0 ≤ exp L * (|g x| + ∫ y, |g y| ∂μ) := by positivity
  rw [h6]
  calc |exp (g x) - 1 + (1 - Z)| ≤ exp L * (|g x| + ∫ y, |g y| ∂μ) := h1.trans h5
    _ = exp L * (|g x| + ∫ y, |g y| ∂μ) * 1 := by ring
    _ ≤ exp L * (|g x| + ∫ y, |g y| ∂μ) * (exp L * Z) := mul_le_mul_of_nonneg_left h2 h7
    _ = _ := by ring

/-- **Mean shift under a bounded tilt.** -/
theorem tilt_mean_close (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (gm : Measurable g)
    {L : ℝ} (hg : ∀ x, |g x| ≤ L) {f : α → ℝ} (fi : Integrable f μ) :
    |∫ x, f x ∂μ.tilted g - ∫ x, f x ∂μ| ≤
      exp (2 * L) * (∫ x, |f x| * |g x| ∂μ + (∫ x, |f x| ∂μ) * ∫ x, |g x| ∂μ) := by
  obtain ⟨hei, hZ, -⟩ := tilt_Z_bounds μ gm hg
  set Z := ∫ y, exp (g y) ∂μ
  have hZ0 : 0 < Z := (exp_pos _).trans_le hZ
  have hgi : Integrable (fun x => |g x|) μ :=
    Integrable.mono' (integrable_const L) gm.abs.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_abs]; exact hg x)
  have hfg : Integrable (fun x => |f x| * |g x|) μ := by
    refine (fi.abs.mul_const L).mono' (fi.abs.aestronglyMeasurable.mul gm.abs.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_abs]
    exact mul_le_mul_of_nonneg_left (hg x) (abs_nonneg _)
  have hexpb : ∀ x, exp (g x) / Z ≤ exp L / Z := fun x =>
    div_le_div_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans (hg x))) hZ0.le
  have hdi : Integrable (fun x => (exp (g x) / Z) • f x) μ := by
    refine (fi.abs.const_mul (exp L / Z)).mono' ((gm.exp.div_const Z).aestronglyMeasurable.smul
      fi.aestronglyMeasurable) (Filter.Eventually.of_forall fun x => ?_)
    rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (div_pos (exp_pos _) hZ0)]
    exact mul_le_mul_of_nonneg_right (hexpb x) (abs_nonneg _)
  rw [integral_tilted, ← integral_sub hdi fi]
  have hmaj : ∀ x, ‖(exp (g x) / Z) • f x - f x‖ ≤
      exp (2 * L) * (|f x| * |g x| + |f x| * ∫ y, |g y| ∂μ) := by
    intro x
    rw [smul_eq_mul, show exp (g x) / Z * f x - f x = (exp (g x) / Z - 1) * f x by ring,
      Real.norm_eq_abs, abs_mul]
    have := tilt_ratio_dev μ gm hg x
    calc |exp (g x) / Z - 1| * |f x| ≤ exp (2 * L) * (|g x| + ∫ y, |g y| ∂μ) * |f x| :=
          mul_le_mul_of_nonneg_right this (abs_nonneg _)
      _ = _ := by ring
  calc |∫ x, ((exp (g x) / Z) • f x - f x) ∂μ|
      ≤ ∫ x, exp (2 * L) * (|f x| * |g x| + |f x| * ∫ y, |g y| ∂μ) ∂μ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le ((hfg.add (fi.abs.mul_const _)).const_mul _)
          (Filter.Eventually.of_forall hmaj)
    _ = _ := by
        rw [MeasureTheory.integral_const_mul, integral_add hfg (fi.abs.mul_const _),
          integral_mul_const]

/-- **Nonnegative moments under a bounded tilt.** -/
theorem tilt_le (μ : Measure α) [IsProbabilityMeasure μ] {g : α → ℝ} (gm : Measurable g)
    {L : ℝ} (hg : ∀ x, |g x| ≤ L) {f : α → ℝ} (f0 : ∀ x, 0 ≤ f x) (fi : Integrable f μ) :
    ∫ x, f x ∂μ.tilted g ≤ exp (2 * L) * ∫ x, f x ∂μ := by
  obtain ⟨hei, hZ, -⟩ := tilt_Z_bounds μ gm hg
  set Z := ∫ y, exp (g y) ∂μ
  have hZ0 : 0 < Z := (exp_pos _).trans_le hZ
  have hr : ∀ x, exp (g x) / Z ≤ exp (2 * L) := by
    intro x
    rw [div_le_iff₀ hZ0]
    calc exp (g x) ≤ exp L := exp_le_exp.mpr ((le_abs_self _).trans (hg x))
      _ = exp (2 * L) * exp (-L) := by rw [← exp_add]; ring_nf
      _ ≤ exp (2 * L) * Z := mul_le_mul_of_nonneg_left hZ (exp_pos _).le
  rw [integral_tilted, ← integral_const_mul]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => ?_) (fi.const_mul _)
    (Filter.Eventually.of_forall fun x => ?_)
  · exact smul_nonneg (div_pos (exp_pos _) hZ0).le (f0 x)
  · simp only [smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hr x) (f0 x)

/-! ### Means of the strip half widths under an iid law -/

theorem sum_sq_integrable_sample {p k : ℕ} (Q : ProbabilityMeasure (Vec p)) {f : Vec p → ℝ}
    (fm : Measurable f) (f2 : Integrable (fun y => f y ^ 2) (Q : Measure (Vec p))) :
    Integrable (fun a : Rows k p => (∑ i, f (a i)) ^ 2) (sample Q k) := by
  have hc : ∀ i : Fin k, Integrable (fun a : Rows k p => f (a i) ^ 2) (sample Q k) := fun i =>
    pi_coord_integrableG (fun _ => (Q : Measure (Vec p))) i f2
  have hs0 : Integrable (fun a : Rows k p => ∑ i, f (a i) ^ 2) (sample Q k) :=
    integrable_finset_sum _ fun i _ => hc i
  refine (hs0.const_mul (k : ℝ)).mono'
    ((Finset.measurable_sum _ fun i _ => fm.comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun a => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => f (a i))
  simpa using this

theorem sum_sq_mean_sample {p k : ℕ} (Q : ProbabilityMeasure (Vec p)) {f : Vec p → ℝ}
    (fm : Measurable f) (f1 : Integrable f (Q : Measure (Vec p)))
    (f2 : Integrable (fun y => f y ^ 2) (Q : Measure (Vec p))) :
    ∫ a, (∑ i, f (a i)) ^ 2 ∂(sample Q k) ≤
      k * ∫ y, f y ^ 2 ∂(Q : Measure (Vec p)) + (k * ∫ y, f y ∂(Q : Measure (Vec p))) ^ 2 := by
  have h := pi_sq_sum_leG (fun _ : Fin k => (Q : Measure (Vec p))) Finset.univ (fun _ => f)
    (fun _ => fm) (fun _ => f1) (fun _ => f2)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h

theorem stripHalf_integrable {p k : ℕ} (Q : ProbabilityMeasure (Vec p)) (N : ℕ) (s : ℝ)
    {φ : Vec p → ℝ} (φm : Measurable φ) (j : Fin p) {w : Rows k p → ℝ}
    (wi : Integrable w (sample Q k))
    (Y2 : Integrable (fun y : Vec p => (y j ^ 2 - 1) ^ 2) (Q : Measure (Vec p)))
    (φ2 : Integrable (fun y => φ y ^ 2) (Q : Measure (Vec p))) :
    Integrable (stripHalf N s φ j w) (sample Q k) := by
  have Ym : Measurable fun y : Vec p => y j ^ 2 - 1 := by fun_prop
  have i1 := sum_sq_integrable_sample (k := k) Q Ym Y2
  have i2 := sum_sq_integrable_sample (k := k) Q φm φ2
  unfold stripHalf halfDelta halfR
  simp_rw [div_pow]
  exact ((wi.const_mul _).add ((i1.div_const _).const_mul _)).add ((i2.div_const _).const_mul _)

/-- **Mean of a strip half width.** -/
theorem stripHalf_mean_le {p k : ℕ} (Q : ProbabilityMeasure (Vec p)) (N : ℕ) {s : ℝ} (hs : 0 < s)
    {φ : Vec p → ℝ} (φm : Measurable φ) (j : Fin p) {w : Rows k p → ℝ}
    (wi : Integrable w (sample Q k))
    (Y1 : Integrable (fun y : Vec p => y j ^ 2 - 1) (Q : Measure (Vec p)))
    (Y2 : Integrable (fun y : Vec p => (y j ^ 2 - 1) ^ 2) (Q : Measure (Vec p)))
    (φ1 : Integrable φ (Q : Measure (Vec p)))
    (φ2 : Integrable (fun y => φ y ^ 2) (Q : Measure (Vec p))) :
    ∫ a, stripHalf N s φ j w a ∂(sample Q k) ≤
      5 / 4 * ∫ a, w a ∂(sample Q k) +
        (2 * s + 1 / s) * ((k * ∫ y, (y j ^ 2 - 1) ^ 2 ∂(Q : Measure (Vec p)) +
          (k * ∫ y, (y j ^ 2 - 1) ∂(Q : Measure (Vec p))) ^ 2) / (N : ℝ) ^ 2) +
        s / 2 * ((k * ∫ y, φ y ^ 2 ∂(Q : Measure (Vec p)) +
          (k * ∫ y, φ y ∂(Q : Measure (Vec p))) ^ 2) / sqrt (N : ℝ) ^ 2) := by
  have Ym : Measurable fun y : Vec p => y j ^ 2 - 1 := by fun_prop
  have i1 := sum_sq_integrable_sample (k := k) Q Ym Y2
  have i2 := sum_sq_integrable_sample (k := k) Q φm φ2
  have m1 := sum_sq_mean_sample (k := k) Q Ym Y1 Y2
  have m2 := sum_sq_mean_sample (k := k) Q φm φ1 φ2
  unfold stripHalf halfDelta halfR
  simp_rw [div_pow]
  have hA : Integrable (fun a : Rows k p => 5 / 4 * w a) (sample Q k) := wi.const_mul _
  have hB : Integrable (fun a : Rows k p => (2 * s + 1 / s) *
      ((∑ i, (a i j ^ 2 - 1)) ^ 2 / (N : ℝ) ^ 2)) (sample Q k) := (i1.div_const _).const_mul _
  have hC : Integrable (fun a : Rows k p => s / 2 * ((∑ i, φ (a i)) ^ 2 / sqrt (N : ℝ) ^ 2))
      (sample Q k) := (i2.div_const _).const_mul _
  have hAB : Integrable (fun a : Rows k p => 5 / 4 * w a + (2 * s + 1 / s) *
      ((∑ i, (a i j ^ 2 - 1)) ^ 2 / (N : ℝ) ^ 2)) (sample Q k) := hA.add hB
  rw [integral_add hAB hC, integral_add hA hB,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_div, integral_div]
  have c1 : 0 ≤ 2 * s + 1 / s := by positivity
  have c2 : 0 ≤ s / 2 := by positivity
  gcongr

end Section813
end OrdinaryWildThreeHalves
