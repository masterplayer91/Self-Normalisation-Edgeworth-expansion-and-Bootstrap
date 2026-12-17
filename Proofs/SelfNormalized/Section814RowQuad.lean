/-
  Row-additive/quadratic width majorants over the bootstrap weights (GAP 5 fix, part 5).
  `rqFull ψ φ w = Σᵢ ψᵢ(wᵢ) + Σₖ (Σᵢ φₖᵢ(wᵢ))²` splits over any coordinate set into halves
  `rqHalf J` (each depending on the coordinates in `J` only); the mean of a half under any product
  law is bounded by row moments, and under the tilted weight marginals by untilted row moments.
-/
import SelfNormalized.Section814WeightCross

open MeasureTheory Real Finset

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- A row-additive/quadratic width. -/
def rqFull (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (w : Vec n) : ℝ :=
  ∑ i, ψ i (w i) + ∑ k, (∑ i, φ k i (w i)) ^ 2

/-- Its half over the coordinates in `J`. -/
def rqHalf (J : Finset (Fin n)) (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (w : Vec n) : ℝ :=
  ∑ i ∈ J, ψ i (w i) + 2 * ∑ k, (∑ i ∈ J, φ k i (w i)) ^ 2

theorem rq_split (I : Finset (Fin n)) (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (w : Vec n) :
    rqFull ψ φ w ≤ rqHalf I ψ φ w + rqHalf Iᶜ ψ φ w := by
  unfold rqFull rqHalf
  rw [← sum_add_sum_compl I (fun i => ψ i (w i))]
  have h : ∀ k, (∑ i, φ k i (w i)) ^ 2 ≤
      2 * (∑ i ∈ I, φ k i (w i)) ^ 2 + 2 * (∑ i ∈ Iᶜ, φ k i (w i)) ^ 2 := fun k => by
    rw [← sum_add_sum_compl I (fun i => φ k i (w i))]
    nlinarith [sq_nonneg ((∑ i ∈ I, φ k i (w i)) - ∑ i ∈ Iᶜ, φ k i (w i))]
  have := sum_le_sum fun k (_ : k ∈ univ) => h k
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith

theorem rqHalf_merge (I : Finset (Fin n)) (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ)
    (u v : Vec n) : rqHalf I ψ φ (mergeI I u v) = rqHalf I ψ φ u := by
  unfold rqHalf mergeI
  congr 1
  · exact sum_congr rfl fun i hi => by simp [hi]
  · congr 1; exact sum_congr rfl fun k _ => by
      congr 1; exact sum_congr rfl fun i hi => by simp [hi]

theorem rqHalf_merge_compl (I : Finset (Fin n)) (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ)
    (u v : Vec n) : rqHalf Iᶜ ψ φ (mergeI I u v) = rqHalf Iᶜ ψ φ v := by
  have := rqHalf_merge Iᶜ ψ φ v u
  rwa [mergeI_compl] at this

theorem rqHalf_measurable (J : Finset (Fin n)) {ψ : Fin n → ℝ → ℝ} {φ : ι → Fin n → ℝ → ℝ}
    (hψ : ∀ i, Measurable (ψ i)) (hφ : ∀ k i, Measurable (φ k i)) :
    Measurable (rqHalf J ψ φ) := by
  unfold rqHalf
  refine (Finset.measurable_sum _ fun i _ => (hψ i).comp (measurable_pi_apply i)).add
    (measurable_const.mul (Finset.measurable_sum _ fun k _ => ?_))
  exact (Finset.measurable_sum _ fun i _ => (hφ k i).comp (measurable_pi_apply i)).pow_const 2

theorem rqHalf_nonneg (J : Finset (Fin n)) {ψ : Fin n → ℝ → ℝ} (φ : ι → Fin n → ℝ → ℝ)
    (hψ : ∀ i y, 0 ≤ ψ i y) (w : Vec n) : 0 ≤ rqHalf J ψ φ w := by
  unfold rqHalf
  have := sum_nonneg fun i (_ : i ∈ J) => hψ i (w i)
  have : 0 ≤ ∑ k, (∑ i ∈ J, φ k i (w i)) ^ 2 := sum_nonneg fun k _ => sq_nonneg _
  linarith

/-! ### Integrals of coordinate functions under a product law -/

theorem pi_prod_integral_fam (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)]
    (F : Fin n → ℝ → ℝ) :
    ∫ w, ∏ j, F j (w j) ∂Measure.pi m = ∏ j, ∫ y, F j y ∂m j := by
  let ms : ∀ _ : Fin n, MeasureSpace ℝ := fun j => ⟨m j⟩
  exact @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _ => ℝ) F ms
    (fun j => inferInstanceAs (SigmaFinite (m j)))

theorem pi_coord_integral (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)] (i : Fin n)
    (f : ℝ → ℝ) : ∫ w, f (w i) ∂Measure.pi m = ∫ y, f y ∂m i := by
  have h := pi_prod_integral_fam m (fun j y => if j = i then f y else 1)
  have e1 : (fun w : Vec n => ∏ j, (if j = i then f (w j) else 1)) = fun w => f (w i) := by
    funext w; rw [prod_ite_eq']; simp
  have e2 : ∏ j, ∫ y, (if j = i then f y else 1) ∂m j = ∫ y, f y ∂m i := by
    rw [show (fun j => ∫ y, (if j = i then f y else 1) ∂m j) =
        fun j => if j = i then ∫ y, f y ∂m i else 1 from funext fun j => by
          by_cases hj : j = i
          · subst hj; simp
          · simp [hj]]
    rw [prod_ite_eq']; simp
  rw [← e2, ← h, e1]

theorem pi_pair_integral (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)] {i l : Fin n}
    (hil : i ≠ l) (f g : ℝ → ℝ) :
    ∫ w, f (w i) * g (w l) ∂Measure.pi m = (∫ y, f y ∂m i) * ∫ y, g y ∂m l := by
  have h := pi_prod_integral_fam m
    (fun j y => (if j = i then f y else 1) * (if j = l then g y else 1))
  have e1 : (fun w : Vec n => ∏ j, ((if j = i then f (w j) else 1) * (if j = l then g (w j) else 1))) =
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

theorem pi_map_eval (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)] (i : Fin n) :
    (Measure.pi m).map (fun w => w i) = m i := by
  ext S hS
  rw [Measure.map_apply (measurable_pi_apply i) hS]
  have e : (fun w : Vec n => w i) ⁻¹' S = Set.univ.pi (fun j => if j = i then S else Set.univ) := by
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

theorem pi_coord_integrable (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)] (i : Fin n)
    {f : ℝ → ℝ} (hf : Integrable f (m i)) : Integrable (fun w : Vec n => f (w i)) (Measure.pi m) := by
  rw [← pi_map_eval m i] at hf
  exact hf.comp_measurable (measurable_pi_apply i)

/-- **Second moment of a coordinate sum under a product law.** -/
theorem pi_sq_sum_le (m : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (m i)] (J : Finset (Fin n))
    (f : Fin n → ℝ → ℝ) (hfm : ∀ i, Measurable (f i))
    (hf : ∀ i, Integrable (f i) (m i)) (hf2 : ∀ i, Integrable (fun y => f i y ^ 2) (m i)) :
    ∫ w, (∑ i ∈ J, f i (w i)) ^ 2 ∂Measure.pi m ≤
      ∑ i ∈ J, ∫ y, f i y ^ 2 ∂m i + (∑ i ∈ J, ∫ y, f i y ∂m i) ^ 2 := by
  have hX2 : ∀ i, Integrable (fun w : Vec n => f i (w i) ^ 2) (Measure.pi m) :=
    fun i => pi_coord_integrable m i (hf2 i)
  have hXX : ∀ i l, Integrable (fun w : Vec n => f i (w i) * f l (w l)) (Measure.pi m) := fun i l => by
    refine ((hX2 i).add (hX2 l)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact (((hfm i).comp (measurable_pi_apply i)).mul
        ((hfm l).comp (measurable_pi_apply l))).aestronglyMeasurable
    · simp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_mul]
      nlinarith [sq_nonneg (|f i (w i)| - |f l (w l)|), sq_abs (f i (w i)), sq_abs (f l (w l))]
  have e : (fun w : Vec n => (∑ i ∈ J, f i (w i)) ^ 2) =
      fun w => ∑ i ∈ J, ∑ l ∈ J, f i (w i) * f l (w l) := by
    funext w; rw [sq, sum_mul_sum]
  rw [e, integral_finset_sum _ fun i _ => integrable_finset_sum _ fun l _ => hXX i l]
  simp_rw [integral_finset_sum _ fun l _ => hXX _ l]
  have hpair : ∀ i l, ∫ w, f i (w i) * f l (w l) ∂Measure.pi m =
      if i = l then ∫ y, f i y ^ 2 ∂m i else (∫ y, f i y ∂m i) * ∫ y, f l y ∂m l := fun i l => by
    split_ifs with h
    · subst h
      rw [← pi_coord_integral m i (fun y => f i y ^ 2)]
      congr 1; funext w; ring
    · exact pi_pair_integral m h (f i) (f l)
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

/-! ### One-row tilts of bounded weights -/

theorem tiltNorm_bounds {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t : ℝ) :
    Real.exp (-(|t| * B)) ≤ tiltNorm ν t ∧ tiltNorm ν t ≤ Real.exp (|t| * B) := by
  have hi := exp_tilt_integrable weights t
  have hb : ∀ᵐ y ∂(ν : Measure ℝ), |t * y| ≤ |t| * B :=
    (weight_support weights).mono fun y hy => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg t)
  constructor
  · have := integral_mono_ae (integrable_const (Real.exp (-(|t| * B)))) hi
      (hb.mono fun y hy => Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).1]))
    simpa [tiltNorm] using this
  · have := integral_mono_ae hi (integrable_const (Real.exp (|t| * B)))
      (hb.mono fun y hy => Real.exp_le_exp.mpr (by linarith [(abs_le.mp hy).2]))
    simpa [tiltNorm] using this

theorem tiltRatio_ae {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t : ℝ) :
    ∀ᵐ y ∂(ν : Measure ℝ), Real.exp (-(2 * (|t| * B))) ≤ Real.exp (t * y) / tiltNorm ν t ∧
      Real.exp (t * y) / tiltNorm ν t ≤ Real.exp (2 * (|t| * B)) := by
  obtain ⟨hl, hu⟩ := tiltNorm_bounds weights t
  have hZ : 0 < tiltNorm ν t := (Real.exp_pos _).trans_le hl
  refine (weight_support weights).mono fun y hy => ?_
  have hty : |t * y| ≤ |t| * B := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg t)
  have h1 := (abs_le.mp hty)
  constructor
  · rw [le_div_iff₀ hZ]
    calc Real.exp (-(2 * (|t| * B))) * tiltNorm ν t ≤
          Real.exp (-(2 * (|t| * B))) * Real.exp (|t| * B) :=
            mul_le_mul_of_nonneg_left hu (Real.exp_pos _).le
      _ = Real.exp (-(|t| * B)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (t * y) := Real.exp_le_exp.mpr h1.1
  · rw [div_le_iff₀ hZ]
    calc Real.exp (t * y) ≤ Real.exp (|t| * B) := Real.exp_le_exp.mpr h1.2
      _ = Real.exp (2 * (|t| * B)) * Real.exp (-(|t| * B)) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (2 * (|t| * B)) * tiltNorm ν t :=
            mul_le_mul_of_nonneg_left hl (Real.exp_pos _).le

theorem integral_tilt_row (ν : ProbabilityMeasure ℝ) (t : ℝ) (f : ℝ → ℝ) :
    ∫ y, f y ∂(ν : Measure ℝ).tilted (fun y => t * y) =
      ∫ y, Real.exp (t * y) / tiltNorm ν t * f y ∂(ν : Measure ℝ) := by
  rw [integral_tilted]; rfl

/-- A nonnegative row function under a one-row tilt. -/
theorem tilted_row_le {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t : ℝ)
    {f : ℝ → ℝ} (hf0 : ∀ y, 0 ≤ f y) (hf : Integrable f (ν : Measure ℝ)) :
    ∫ y, f y ∂(ν : Measure ℝ).tilted (fun y => t * y) ≤
      Real.exp (2 * (|t| * B)) * ∫ y, f y ∂(ν : Measure ℝ) := by
  rw [integral_tilt_row, ← integral_const_mul]
  refine integral_mono_ae ?_ (hf.const_mul _) ((tiltRatio_ae weights t).mono fun y hy =>
    mul_le_mul_of_nonneg_right hy.2 (hf0 y))
  refine hf.bdd_mul' (c := Real.exp (2 * (|t| * B))) ?_ ?_
  · exact ((measurable_const.mul measurable_id).exp.div_const _).aestronglyMeasurable
  · refine (tiltRatio_ae weights t).mono fun y hy => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le
      (tiltNorm_pos ν t weights).le)]
    exact hy.2

/-- The mean of a row function moves by at most `(e^{2|t|B} − 1) E|f|` under a one-row tilt. -/
theorem tilted_row_dev {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f (ν : Measure ℝ)) :
    |∫ y, f y ∂(ν : Measure ℝ).tilted (fun y => t * y) - ∫ y, f y ∂(ν : Measure ℝ)| ≤
      (Real.exp (2 * (|t| * B)) - 1) * ∫ y, |f y| ∂(ν : Measure ℝ) := by
  have hρi : Integrable (fun y => Real.exp (t * y) / tiltNorm ν t * f y) (ν : Measure ℝ) := by
    refine hf.bdd_mul' (c := Real.exp (2 * (|t| * B))) ?_ ?_
    · exact ((measurable_const.mul measurable_id).exp.div_const _).aestronglyMeasurable
    · refine (tiltRatio_ae weights t).mono fun y hy => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (Real.exp_pos _).le
        (tiltNorm_pos ν t weights).le)]
      exact hy.2
  rw [integral_tilt_row, ← integral_sub hρi hf, ← integral_const_mul]
  refine (abs_integral_le_integral_abs).trans (integral_mono_ae (hρi.sub hf).abs
    (hf.abs.const_mul _) ((tiltRatio_ae weights t).mono fun y hy => ?_))
  have hlow : 1 - Real.exp (-(2 * (|t| * B))) ≤ Real.exp (2 * (|t| * B)) - 1 := by
    set x := 2 * (|t| * B)
    have e : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have := mul_nonneg (sq_nonneg (Real.exp x - 1)) (Real.exp_pos (-x)).le
    nlinarith
  have hr : |Real.exp (t * y) / tiltNorm ν t - 1| ≤ Real.exp (2 * (|t| * B)) - 1 := by
    rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
  dsimp only
  rw [show Real.exp (t * y) / tiltNorm ν t * f y - f y =
    (Real.exp (t * y) / tiltNorm ν t - 1) * f y by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hr (abs_nonneg _)

theorem exp_two_sub_one_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1) :
    Real.exp (2 * x) - 1 ≤ 2 * Real.exp 2 * x := by
  have h := Real.add_one_le_exp (-(2 * x))
  have e : Real.exp (2 * x) * Real.exp (-(2 * x)) = 1 := by rw [← Real.exp_add]; simp
  have h2 : Real.exp (2 * x) ≤ Real.exp 2 := Real.exp_le_exp.mpr (by linarith)
  have hp := Real.exp_pos (2 * x)
  nlinarith [mul_le_mul_of_nonneg_left h hp.le]

theorem tilted_row_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t : ℝ)
    {f : ℝ → ℝ} (hf : Integrable f (ν : Measure ℝ)) :
    Integrable f ((ν : Measure ℝ).tilted (fun y => t * y)) := by
  rw [integrable_tilted_iff (exp_tilt_integrable weights t)]
  refine hf.bdd_mul' (c := Real.exp (|t| * B)) ((measurable_const.mul measurable_id).exp.aestronglyMeasurable) ?_
  refine (weight_support weights).mono fun y hy => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg t)

/-- **Mean of a half-width under the column tilt**, by untilted row moments. -/
theorem rqHalf_tilted_mean {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (a : Vec n) (θ : ℝ) (hτ : ∀ i, |θ * a i| * B ≤ 1) (J : Finset (Fin n))
    (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (hψm : ∀ i, Measurable (ψ i))
    (hφm : ∀ k i, Measurable (φ k i)) (hψ0 : ∀ i y, 0 ≤ ψ i y)
    (hψ : ∀ i, Integrable (ψ i) (ν : Measure ℝ)) (hφ : ∀ k i, Integrable (φ k i) (ν : Measure ℝ))
    (hφ2 : ∀ k i, Integrable (fun y => φ k i y ^ 2) (ν : Measure ℝ)) :
    ∫ w, rqHalf J ψ φ w ∂(sample ν n).tilted (fun w => θ * linW a w) ≤
      Real.exp 2 * ∑ i ∈ J, ∫ y, ψ i y ∂(ν : Measure ℝ) +
        2 * ∑ k, (Real.exp 2 * ∑ i ∈ J, ∫ y, φ k i y ^ 2 ∂(ν : Measure ℝ) +
          (∑ i ∈ J, (|∫ y, φ k i y ∂(ν : Measure ℝ)| +
            2 * Real.exp 2 * (|θ * a i| * B) * ∫ y, |φ k i y| ∂(ν : Measure ℝ))) ^ 2) := by
  rw [tilt_pi ν θ weights a]
  set m : Fin n → Measure ℝ := fun i => (ν : Measure ℝ).tilted (fun y => (θ * a i) * y) with hm
  haveI : ∀ i, IsProbabilityMeasure (m i) :=
    fun i => isProbabilityMeasure_tilted (exp_tilt_integrable weights (θ * a i))
  have hB0 : ∀ i, 0 ≤ |θ * a i| * B := fun i => by
    have h := tiltRatio_ae weights (θ * a i)
    obtain ⟨y, hy⟩ := h.exists
    have h1 := Real.exp_le_exp.mp (hy.1.trans hy.2)
    linarith
  have hE : ∀ i, Real.exp (2 * (|θ * a i| * B)) ≤ Real.exp 2 :=
    fun i => Real.exp_le_exp.mpr (by linarith [hτ i])
  -- integrability under the tilted marginals
  have iψ : ∀ i, Integrable (ψ i) (m i) := fun i => tilted_row_integrable weights _ (hψ i)
  have iφ : ∀ k i, Integrable (φ k i) (m i) := fun k i => tilted_row_integrable weights _ (hφ k i)
  have iφ2 : ∀ k i, Integrable (fun y => φ k i y ^ 2) (m i) :=
    fun k i => tilted_row_integrable weights _ (hφ2 k i)
  have iX : ∀ i, Integrable (fun w : Vec n => ψ i (w i)) (Measure.pi m) :=
    fun i => pi_coord_integrable m i (iψ i)
  have iS : ∀ k, Integrable (fun w : Vec n => (∑ i ∈ J, φ k i (w i)) ^ 2) (Measure.pi m) := fun k => by
    refine ((integrable_finset_sum J fun i _ => pi_coord_integrable m i (iφ2 k i)).const_mul
      (J.card : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((Finset.measurable_sum _ fun i _ =>
        (hφm k i).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := sq_sum_le_card_mul_sum_sq (s := J) (f := fun i => φ k i (w i))
      simpa [Finset.sum_apply] using this
  have e : ∫ w, rqHalf J ψ φ w ∂Measure.pi m =
      ∑ i ∈ J, ∫ y, ψ i y ∂m i + 2 * ∑ k, ∫ w, (∑ i ∈ J, φ k i (w i)) ^ 2 ∂Measure.pi m := by
    unfold rqHalf
    rw [integral_add (integrable_finset_sum J fun i _ => iX i)
      ((integrable_finset_sum _ fun k _ => iS k).const_mul 2),
      integral_finset_sum J fun i _ => iX i, integral_const_mul,
      integral_finset_sum _ fun k _ => iS k]
    congr 1
    exact sum_congr rfl fun i _ => pi_coord_integral m i (ψ i)
  rw [e]
  -- the additive part
  have h1 : ∑ i ∈ J, ∫ y, ψ i y ∂m i ≤ Real.exp 2 * ∑ i ∈ J, ∫ y, ψ i y ∂(ν : Measure ℝ) := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => (tilted_row_le weights _ (hψ0 i) (hψ i)).trans
      (mul_le_mul_of_nonneg_right (hE i) (integral_nonneg (hψ0 i)))
  -- the quadratic parts
  have h2 : ∀ k, ∫ w, (∑ i ∈ J, φ k i (w i)) ^ 2 ∂Measure.pi m ≤
      Real.exp 2 * ∑ i ∈ J, ∫ y, φ k i y ^ 2 ∂(ν : Measure ℝ) +
        (∑ i ∈ J, (|∫ y, φ k i y ∂(ν : Measure ℝ)| +
          2 * Real.exp 2 * (|θ * a i| * B) * ∫ y, |φ k i y| ∂(ν : Measure ℝ))) ^ 2 := fun k => by
    refine (pi_sq_sum_le m J (φ k) (hφm k) (iφ k) (iφ2 k)).trans (add_le_add ?_ ?_)
    · rw [mul_sum]
      exact sum_le_sum fun i _ => (tilted_row_le weights _ (fun y => sq_nonneg _) (hφ2 k i)).trans
        (mul_le_mul_of_nonneg_right (hE i) (integral_nonneg fun y => sq_nonneg _))
    · have hdev : ∀ i, |∫ y, φ k i y ∂m i| ≤ |∫ y, φ k i y ∂(ν : Measure ℝ)| +
          2 * Real.exp 2 * (|θ * a i| * B) * ∫ y, |φ k i y| ∂(ν : Measure ℝ) := fun i => by
        have d := tilted_row_dev weights (θ * a i) (hφ k i)
        have d2 := exp_two_sub_one_le (hB0 i) (hτ i)
        have hI : 0 ≤ ∫ y, |φ k i y| ∂(ν : Measure ℝ) := integral_nonneg fun y => abs_nonneg _
        have d3 := mul_le_mul_of_nonneg_right d2 hI
        have := abs_sub_abs_le_abs_sub (∫ y, φ k i y ∂m i) (∫ y, φ k i y ∂(ν : Measure ℝ))
        linarith
      have hs : |∑ i ∈ J, ∫ y, φ k i y ∂m i| ≤ ∑ i ∈ J, (|∫ y, φ k i y ∂(ν : Measure ℝ)| +
          2 * Real.exp 2 * (|θ * a i| * B) * ∫ y, |φ k i y| ∂(ν : Measure ℝ)) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => hdev i)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have h2s := sum_le_sum fun k (_ : k ∈ univ) => h2 k
  linarith

theorem rqHalf_tilted_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (a : Vec n) (θ : ℝ) (J : Finset (Fin n))
    (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ)
    (hφm : ∀ k i, Measurable (φ k i))
    (hψ : ∀ i, Integrable (ψ i) (ν : Measure ℝ))
    (hφ2 : ∀ k i, Integrable (fun y => φ k i y ^ 2) (ν : Measure ℝ)) :
    Integrable (rqHalf J ψ φ) ((sample ν n).tilted (fun w => θ * linW a w)) := by
  rw [tilt_pi ν θ weights a]
  set m : Fin n → Measure ℝ := fun i => (ν : Measure ℝ).tilted (fun y => (θ * a i) * y) with hm
  haveI : ∀ i, IsProbabilityMeasure (m i) :=
    fun i => isProbabilityMeasure_tilted (exp_tilt_integrable weights (θ * a i))
  have iψ : ∀ i, Integrable (ψ i) (m i) := fun i => tilted_row_integrable weights _ (hψ i)
  have iφ2 : ∀ k i, Integrable (fun y => φ k i y ^ 2) (m i) :=
    fun k i => tilted_row_integrable weights _ (hφ2 k i)
  have iX : ∀ i, Integrable (fun w : Vec n => ψ i (w i)) (Measure.pi m) :=
    fun i => pi_coord_integrable m i (iψ i)
  have iS : ∀ k, Integrable (fun w : Vec n => (∑ i ∈ J, φ k i (w i)) ^ 2) (Measure.pi m) := fun k => by
    refine ((integrable_finset_sum J fun i _ => pi_coord_integrable m i (iφ2 k i)).const_mul
      (J.card : ℝ)).mono' ?_ (Filter.Eventually.of_forall fun w => ?_)
    · exact ((Finset.measurable_sum _ fun i _ =>
        (hφm k i).comp (measurable_pi_apply i)).pow_const 2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have := sq_sum_le_card_mul_sum_sq (s := J) (f := fun i => φ k i (w i))
      simpa [Finset.sum_apply] using this
  unfold rqHalf
  exact (integrable_finset_sum J fun i _ => iX i).add
    ((integrable_finset_sum _ fun k _ => iS k).const_mul 2)

/-- The `Q`/shift part of a column width as a row-quadratic form. -/
def qgPhi (a β : Vec n) (s : ℝ) : Fin 2 → Fin n → ℝ → ℝ :=
  fun k i y => if k = 0 then Real.sqrt ((s + 1) / 2) * (a i ^ 2 * (y ^ 2 - 1))
    else β i / Real.sqrt 2 * (y ^ 2 - 1)

theorem qg_eq (a β : Vec n) {s : ℝ} (hs : 0 ≤ s) (w : Vec n) :
    s * quadQ a w ^ 2 / 2 + (liftSum 0 β w ^ 2 + quadQ a w ^ 2) / 2 =
      rqFull (fun _ _ => 0) (qgPhi a β s) w := by
  unfold rqFull qgPhi quadQ liftSum
  simp only [sum_const_zero, zero_add, Fin.sum_univ_two, Fin.one_eq_zero_iff, if_true,
    one_ne_zero, if_false, Pi.zero_apply, zero_mul]
  have h2 : ∑ x, β x / Real.sqrt 2 * (w x ^ 2 - 1) = (∑ x, β x * (w x ^ 2 - 1)) / Real.sqrt 2 := by
    rw [sum_div]; exact sum_congr rfl fun x _ => by ring
  rw [h2, ← mul_sum, mul_pow, div_pow, Real.sq_sqrt (by linarith),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring

/-! ### Algebra of row-quadratic widths -/

theorem rqFull_add {ι' : Type*} [Fintype ι'] (ψ₁ ψ₂ : Fin n → ℝ → ℝ) (φ₁ : ι → Fin n → ℝ → ℝ)
    (φ₂ : ι' → Fin n → ℝ → ℝ) (w : Vec n) :
    rqFull ψ₁ φ₁ w + rqFull ψ₂ φ₂ w =
      rqFull (fun i y => ψ₁ i y + ψ₂ i y) (Sum.elim φ₁ φ₂) w := by
  unfold rqFull
  rw [Fintype.sum_sum_type, sum_add_distrib]
  simp only [Sum.elim_inl, Sum.elim_inr]
  ring

theorem rqFull_smul (c : ℝ) (hc : 0 ≤ c) (ψ : Fin n → ℝ → ℝ) (φ : ι → Fin n → ℝ → ℝ) (w : Vec n) :
    c * rqFull ψ φ w = rqFull (fun i y => c * ψ i y) (fun k i y => Real.sqrt c * φ k i y) w := by
  unfold rqFull
  rw [mul_add, mul_sum, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum, mul_pow, Real.sq_sqrt hc]

theorem rqFull_const (hn : 0 < n) (C : ℝ) (w : Vec n) :
    rqFull (fun _ _ => C / n) (fun (k : Empty) _ _ => (0 : ℝ)) w = C := by
  unfold rqFull
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.univ_eq_empty,
    sum_empty, add_zero]
  field_simp

/-- `|Σᵢ fᵢ(wᵢ)| ≤ ε/2 + (Σᵢ fᵢ(wᵢ))²/(2ε)` as a row-quadratic width. -/
theorem abs_sum_le_rq (hn : 0 < n) (f : Fin n → ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (w : Vec n) :
    |∑ i, f i (w i)| ≤ rqFull (fun _ _ => ε / 2 / n)
      (fun (_ : Unit) i y => f i y / Real.sqrt (2 * ε)) w := by
  unfold rqFull
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Fintype.univ_punit,
    sum_singleton]
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have e1 : (n : ℝ) * (ε / 2 / n) = ε / 2 := by field_simp; ring
  have e2 : (∑ i, f i (w i) / Real.sqrt (2 * ε)) ^ 2 = (∑ i, f i (w i)) ^ 2 / (2 * ε) := by
    rw [← sum_div, div_pow, Real.sq_sqrt (by positivity)]
  rw [e1, show (#{PUnit.unit} : ℕ) = 1 from rfl, Nat.cast_one, one_mul, e2]
  set X := ∑ i, f i (w i)
  rw [abs_le]; constructor
  · have : 0 ≤ (X + ε) ^ 2 / (2 * ε) := by positivity
    have e : (X + ε) ^ 2 / (2 * ε) = X ^ 2 / (2 * ε) + X + ε / 2 := by field_simp; ring
    linarith
  · have : 0 ≤ (X - ε) ^ 2 / (2 * ε) := by positivity
    have e : (X - ε) ^ 2 / (2 * ε) = X ^ 2 / (2 * ε) - X + ε / 2 := by field_simp; ring
    linarith

end Section811
end OrdinaryWildThreeHalves
