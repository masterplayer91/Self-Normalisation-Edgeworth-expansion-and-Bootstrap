/-
  The outer W3 half widths.  Keep the full sample size in the denominator.
  The two parameters for a changed law bound its density and the square of
  its mean shift per unit second moment.  Both are derived below for rowG.
-/
import SelfNormalized.Section815HalfMeans
import SelfNormalized.Section814CorrData

open MeasureTheory Real Finset

noncomputable section
namespace OrdinaryWildThreeHalves.Section813

/-- An expectation estimate that also supplies integrability for finite sums. -/
structure MeanLe {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) (c : ℝ) : Prop where
  integrable : Integrable f μ
  le : ∫ x, f x ∂μ ≤ c

namespace MeanLe

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ} {a b : ℝ}

theorem enlarge (hf : MeanLe μ f a) (hab : a ≤ b) : MeanLe μ f b :=
  ⟨hf.integrable, hf.le.trans hab⟩

theorem add (hf : MeanLe μ f a) (hg : MeanLe μ g b) :
    MeanLe μ (fun x => f x + g x) (a + b) := by
  refine ⟨hf.integrable.add hg.integrable, ?_⟩
  rw [integral_add hf.integrable hg.integrable]
  exact add_le_add hf.le hg.le

theorem scale (hf : MeanLe μ f a) {t : ℝ} (ht : 0 ≤ t) :
    MeanLe μ (fun x => t * f x) (t * a) := by
  refine ⟨hf.integrable.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hf.le ht

theorem div (hf : MeanLe μ f a) {t : ℝ} (ht : 0 ≤ t) :
    MeanLe μ (fun x => f x / t) (a / t) := by
  refine ⟨hf.integrable.div_const _, ?_⟩
  rw [integral_div]
  exact div_le_div_of_nonneg_right hf.le ht

theorem sum {ι : Type*} {F : ι → α → ℝ} {c : ι → ℝ} (S : Finset ι)
    (h : ∀ i ∈ S, MeanLe μ (F i) (c i)) :
    MeanLe μ (fun x => ∑ i ∈ S, F i x) (∑ i ∈ S, c i) := by
  refine ⟨integrable_finset_sum _ (fun i hi => (h i hi).integrable), ?_⟩
  rw [integral_finset_sum _ (fun i hi => (h i hi).integrable)]
  exact sum_le_sum fun i hi => (h i hi).le

theorem dominated (hf : MeanLe μ f a) (gm : Measurable g) (gn : ∀ x, 0 ≤ g x)
    (h : ∀ x, g x ≤ f x) : MeanLe μ g a := by
  have gi : Integrable g μ := hf.integrable.mono' gm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs, abs_of_nonneg (gn x)]; exact h x)
  exact ⟨gi, (integral_mono gi hf.integrable h).trans hf.le⟩

theorem abs_of_sq [IsProbabilityMeasure μ] (hf : MeanLe μ (fun x => f x ^ 2) a)
    (fm : Measurable f) : MeanLe μ (fun x => |f x|) (sqrt a) := by
  have fi := ((memLp_two_iff_integrable_sq fm.aestronglyMeasurable).mpr hf.integrable).integrable
    one_le_two
  exact ⟨fi.abs, (abs_mean_le_sqrt μ fm.aestronglyMeasurable hf.integrable).trans
    (Real.sqrt_le_sqrt hf.le)⟩

theorem comp {β : Type*} [MeasurableSpace β] {ν : Measure β} {T : β → α}
    (hf : MeanLe μ f a) (hT : MeasurePreserving T ν μ) :
    MeanLe ν (fun x => f (T x)) a := by
  refine ⟨(hT.integrable_comp hf.integrable.aestronglyMeasurable).mpr hf.integrable, ?_⟩
  rw [← integral_map hT.measurable.aemeasurable (by rw [hT.map_eq]; exact hf.integrable.aestronglyMeasurable),
    hT.map_eq]
  exact hf.le

end MeanLe

variable {p k N : ℕ} {P Q : ProbabilityMeasure (Vec p)} {A B F m : ℝ} {f : Vec p → ℝ}

/-- The population mean and a raw second moment bound for a row observable. -/
structure RowMoment (P : ProbabilityMeasure (Vec p)) (f : Vec p → ℝ) (m F : ℝ) : Prop where
  meas : Measurable f
  mean : ∫ y, f y ∂(P : Measure (Vec p)) = m
  sq : MeanLe (P : Measure (Vec p)) (fun y => f y ^ 2) F

theorem RowMoment.integrable (hf : RowMoment P f m F) : Integrable f (P : Measure (Vec p)) :=
  ((memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mpr hf.sq.integrable).integrable
    one_le_two

theorem RowMoment.center (hf : RowMoment P f m F) :
    RowMoment P (fun y => f y - m) 0 F := by
  have fi := hf.integrable
  have f2 := hf.sq.integrable
  refine ⟨hf.meas.sub_const _, ?_, ?_⟩
  · rw [integral_sub fi (integrable_const _), hf.mean]; simp
  · have eq : (fun y => (f y - m) ^ 2) = fun y => f y ^ 2 - (2 * m) * f y + m ^ 2 := by
      funext y; ring
    rw [eq]
    have i : Integrable (fun y => f y ^ 2 - (2 * m) * f y) (P : Measure (Vec p)) :=
      f2.sub (fi.const_mul _)
    refine ⟨i.add (integrable_const _), ?_⟩
    rw [integral_add i (integrable_const _), integral_sub f2 (fi.const_mul _), integral_const_mul,
      hf.mean, integral_const, measureReal_univ_eq_one, one_smul]
    nlinarith [hf.sq.le, sq_nonneg m]

/-- Transfer of nonnegative means and centred row means from P to Q. -/
structure HalfLaw (P Q : ProbabilityMeasure (Vec p)) (A B : ℝ) : Prop where
  A0 : 0 ≤ A
  B0 : 0 ≤ B
  transfer : ∀ {u : Vec p → ℝ} {c : ℝ}, MeanLe (P : Measure (Vec p)) u c →
    (∀ y, 0 ≤ u y) → MeanLe (Q : Measure (Vec p)) u (A * c)
  drift : ∀ {u : Vec p → ℝ} {c : ℝ}, RowMoment P u 0 c →
    (∫ y, u y ∂(Q : Measure (Vec p))) ^ 2 ≤ B * c

theorem HalfLaw.base (P : ProbabilityMeasure (Vec p)) : HalfLaw P P 1 0 := by
  refine ⟨zero_le_one, le_rfl, ?_, ?_⟩
  · intro u c hu _; simpa using hu
  · intro u c hu; simp [hu.mean]

theorem abs_prod_mean_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α} {u v : α → ℝ}
    (um : Measurable u) (vm : Measurable v) (u2 : Integrable (fun y => u y ^ 2) μ)
    (v2 : Integrable (fun y => v y ^ 2) μ) :
    ∫ y, |u y| * |v y| ∂μ ≤ sqrt (∫ y, u y ^ 2 ∂μ) * sqrt (∫ y, v y ^ 2 ∂μ) := by
  have hu := ((memLp_two_iff_integrable_sq um.aestronglyMeasurable).mpr u2).norm
  have hv := ((memLp_two_iff_integrable_sq vm.aestronglyMeasurable).mpr v2).norm
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) (f := fun y => |u y|) (g := fun y => |v y|)
    Real.HolderConjugate.two_two (ae_of_all _ fun _ => abs_nonneg _)
    (ae_of_all _ fun _ => abs_nonneg _) (by simpa [Real.norm_eq_abs] using hu)
      (by simpa [Real.norm_eq_abs] using hv)
  simpa only [Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] using h

theorem HalfLaw.tilt {g : Vec p → ℝ} (gm : Measurable g) {L G : ℝ}
    (cap : ∀ y, |g y| ≤ L) (g2 : MeanLe (P : Measure (Vec p)) (fun y => g y ^ 2) G) :
    HalfLaw P (rowTilt P g gm cap) (exp (2 * L)) (4 * (exp (2 * L)) ^ 2 * G) := by
  have G0 : 0 ≤ G := (integral_nonneg fun _ => sq_nonneg _).trans g2.le
  refine ⟨(exp_pos _).le, by positivity, ?_, ?_⟩
  · intro u c hu un
    exact ⟨integrable_row_tilt P gm cap hu.integrable, (tilted_expectation_bound P gm cap
      hu.integrable un).trans (mul_le_mul_of_nonneg_left hu.le (exp_pos _).le)⟩
  · intro u c hu
    have c0 : 0 ≤ c := (integral_nonneg fun _ => sq_nonneg _).trans hu.sq.le
    have h := tilt_mean_close (P : Measure (Vec p)) gm cap hu.integrable
    rw [hu.mean, sub_zero] at h
    have h1 := (abs_prod_mean_le_sqrt hu.meas gm hu.sq.integrable g2.integrable).trans
      (mul_le_mul (Real.sqrt_le_sqrt hu.sq.le) (Real.sqrt_le_sqrt g2.le)
        (sqrt_nonneg _) (sqrt_nonneg _))
    have h2 := mul_le_mul (hu.sq.abs_of_sq hu.meas).le (g2.abs_of_sq gm).le
      (integral_nonneg fun _ => abs_nonneg _) (sqrt_nonneg _)
    have h3 := h.trans (mul_le_mul_of_nonneg_left (add_le_add h1 h2) (exp_pos _).le)
    have h4 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    rw [sq_abs, ← two_mul, mul_pow, mul_pow, mul_pow, Real.sq_sqrt c0, Real.sq_sqrt G0] at h4
    exact h4.trans_eq (by ring)

/-- The actual two signed tilts used in the shifted outer crossing. -/
theorem HalfLaw.rowG_tilt {M κ K h a β σ L : ℝ} (data : dataClass P M κ K)
    (j : Fin p) (hh : 0 ≤ h) (an : 0 ≤ a) (bn : 0 ≤ β) (θp : 0 < a + β)
    (hσ : σ = 1 ∨ σ = -1) (cap : ∀ y, |rowG a β σ h j y| ≤ L) :
    HalfLaw P (rowTilt P (rowG a β σ h j) (rowG_measurable _ _ _ _ _) cap)
      (exp (2 * L)) (4 * exp (2 * L) ^ 2 * ((a + β) ^ 2 * (2 * (M + 1)))) := by
  have q := rowG_sq P data j hh an bn θp hσ
  apply HalfLaw.tilt
  have z : MeanLe (P : Measure (Vec p)) (fun y => (rowG a β σ h j y / (a + β)) ^ 2)
      (2 * (M + 1)) := ⟨q.1, q.2⟩
  have e : (fun y => rowG a β σ h j y ^ 2) =
      fun y => (a + β) ^ 2 * (rowG a β σ h j y / (a + β)) ^ 2 := by
    funext y; rw [← mul_pow, mul_div_cancel₀ _ θp.ne']
  rw [e]
  exact z.scale (sq_nonneg _)

/-- Price per unit row variance. The `B` term is the squared drift of the tilt. -/
def halfCost (N : ℕ) (A B : ℝ) : ℝ := A / N + B

theorem HalfLaw.sum_square (h : HalfLaw P Q A B) (hf : RowMoment P f 0 F)
    (hk : k ≤ N) :
    MeanLe (sample Q k) (fun a => ((∑ i, f (a i)) / N) ^ 2) (halfCost N A B * F) := by
  have h2 := h.transfer hf.sq (fun _ => sq_nonneg _)
  have i := ((memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mpr h2.integrable).integrable
    one_le_two
  have z := sum_sq_mean_sample (k := k) Q hf.meas i h2.integrable
  have hi := sum_sq_integrable_sample (k := k) Q hf.meas h2.integrable
  have hF : 0 ≤ F := (integral_nonneg fun _ => sq_nonneg _).trans hf.sq.le
  have hA := h.A0
  have hB := h.B0
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast hk
  have hrow : 0 ≤ ∫ y, f y ^ 2 ∂(Q : Measure (Vec p)) := integral_nonneg fun _ => sq_nonneg _
  simp_rw [div_pow]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div]
  by_cases hn : N = 0
  · simp [halfCost, hn, mul_nonneg hB hF]
  have np : 0 < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  rw [div_le_iff₀ (by positivity)]
  rw [mul_pow] at z
  refine z.trans ((add_le_add (mul_le_mul hkn h2.le hrow np.le)
    (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg k) hkn 2) (h.drift hf)
      (sq_nonneg _) (sq_nonneg _))).trans_eq ?_)
  unfold halfCost
  field_simp
  ring

theorem HalfLaw.cSum_square (h : HalfLaw P Q A B) (hf : RowMoment P f m F)
    (hk : k ≤ N) :
    MeanLe (sample Q k) (fun a => (cSum f m a / N) ^ 2) (halfCost N A B * F) :=
  h.sum_square hf.center hk

theorem HalfLaw.cSum_abs (h : HalfLaw P Q A B) (hf : RowMoment P f m F)
    (hk : k ≤ N) :
    MeanLe (sample Q k) (fun a => |cSum f m a / N|) (sqrt (halfCost N A B * F)) := by
  refine (h.cSum_square hf hk).abs_of_sq ?_
  unfold cSum
  exact (Finset.measurable_sum _ fun i _ =>
    (hf.meas.comp (measurable_pi_apply i)).sub_const _).div_const _

end OrdinaryWildThreeHalves.Section813
