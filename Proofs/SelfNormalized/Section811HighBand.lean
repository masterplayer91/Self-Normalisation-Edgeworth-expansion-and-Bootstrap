/-
  §8.11, Lemma 8.11.1, high band: under (M) the tilted wild multiplier has a characteristic-function
  deficit, uniformly over bounded tilts and frequencies bounded away from zero.

  `tiltedCF ν t u = E[e^{tW} e^{iuW}]`, `tiltNorm ν t = E e^{tW}`.
  * `tiltedCF_lt`: for `u ≠ 0`, `‖E[e^{tW} e^{iuW}]‖ < E e^{tW}` (a law with a density gives no mass
    to the lattice where `e^{iuW}` has constant phase).
-/
import SelfNormalized.Section811Transform

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

/-- `E[e^{tW} e^{iuW}]` under the multiplier law. -/
def tiltedCF (ν : ProbabilityMeasure ℝ) (t u : ℝ) : ℂ :=
  ∫ w, (Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I) ∂(ν : Measure ℝ)

/-- `E e^{tW}`. -/
def tiltNorm (ν : ProbabilityMeasure ℝ) (t : ℝ) : ℝ := ∫ w, Real.exp (t * w) ∂(ν : Measure ℝ)

/-- A law absolutely continuous with respect to Lebesgue measure gives no mass to countable sets. -/
theorem countable_null {ν : Measure ℝ} (hac : ν ≪ volume) {s : Set ℝ} (hs : s.Countable) :
    ν s = 0 := hac (hs.measure_zero volume)

/-- The phase set `{w : e^{iuw} = z}` is countable for `u ≠ 0`. -/
theorem phase_set_countable {u : ℝ} (hu : u ≠ 0) (z : ℂ) :
    {w : ℝ | Complex.exp ((u * w : ℝ) * I) = z}.Countable := by
  rcases Set.eq_empty_or_nonempty {w : ℝ | Complex.exp ((u * w : ℝ) * I) = z} with h | ⟨w₀, hw₀⟩
  · rw [h]; exact Set.countable_empty
  · refine (Set.countable_range (fun k : ℤ => w₀ + 2 * π * k / u)).mono ?_
    intro w hw
    simp only [Set.mem_setOf_eq] at hw hw₀
    rw [← hw₀] at hw
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hw
    refine ⟨k, ?_⟩
    have hk' : ((u * w : ℝ) : ℂ) = ((u * w₀ + k * (2 * π) : ℝ) : ℂ) := by
      have := congrArg (fun z : ℂ => z / I) hk
      simp only [mul_div_assoc, div_self Complex.I_ne_zero, mul_one] at this
      rw [this]; push_cast; field_simp; ring_nf; rw [Complex.I_sq]; ring
    have hr : u * w = u * w₀ + k * (2 * π) := by exact_mod_cast hk'
    field_simp
    linarith

theorem weight_support {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) :
    ∀ᵐ w ∂(ν : Measure ℝ), |w| ≤ B := weights.2.2

theorem exp_tilt_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t : ℝ) :
    Integrable (fun w => Real.exp (t * w)) (ν : Measure ℝ) :=
  (integrable_const (Real.exp (|t| * B))).mono'
    ((measurable_const.mul measurable_id).exp.aestronglyMeasurable)
    ((weight_support weights).mono fun w hw => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_exp.mpr
      calc t * w ≤ |t * w| := le_abs_self _
        _ = |t| * |w| := abs_mul _ _
        _ ≤ |t| * B := mul_le_mul_of_nonneg_left hw (abs_nonneg _))

theorem tiltNorm_pos (ν : ProbabilityMeasure ℝ) (t : ℝ) {B : ℝ} (weights : weightClass ν B) :
    0 < tiltNorm ν t := by
  unfold tiltNorm
  rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun w => (Real.exp_pos _).le)
    (exp_tilt_integrable weights t)]
  have : Function.support (fun w => Real.exp (t * w)) = Set.univ := by
    ext w; simp [(Real.exp_pos _).ne']
  rw [this, measure_univ]; exact one_pos

theorem tiltedCF_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (t u : ℝ) :
    Integrable (fun w : ℝ => (Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I))
      (ν : Measure ℝ) := by
  refine (exp_tilt_integrable weights t).ofReal.mono' ?_ (ae_of_all _ fun w => ?_)
  · exact (Complex.continuous_ofReal.measurable.comp
      (measurable_const.mul measurable_id).exp).mul
      (Complex.measurable_exp.comp ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul measurable_id)).mul measurable_const)) |>.aestronglyMeasurable
  · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp

/-- A unit complex number with real part `1` is `1`. -/
theorem eq_one_of_norm_re {z : ℂ} (hn : ‖z‖ = 1) (hr : z.re = 1) : z = 1 := by
  have h2 := Complex.sq_norm_sub_sq_re z
  rw [hn, hr] at h2
  have him : z.im = 0 := by nlinarith [sq_nonneg z.im]
  exact Complex.ext hr (by simpa using him)

/-- **Strict deficit at each frequency.** Under (M), for `u ≠ 0`, `‖E[e^{tW} e^{iuW}]‖ < E e^{tW}`. -/
theorem tiltedCF_lt (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (t : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ‖tiltedCF ν t u‖ < tiltNorm ν t := by
  set μ : Measure ℝ := (ν : Measure ℝ)
  set N := tiltedCF ν t u
  have Zpos := tiltNorm_pos ν t weights
  rcases eq_or_ne N 0 with hN | hN
  · rw [hN, norm_zero]; exact Zpos
  set v : ℂ := (starRingEnd ℂ) N / (‖N‖ : ℂ)
  have hNn : (‖N‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.mpr hN).ne'
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
      abs_norm]; exact div_self (norm_pos_iff.mpr hN).ne'
  have hvN : v * N = (‖N‖ : ℂ) := by
    simp only [v]; rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hNn]; push_cast; ring
  have Fi := tiltedCF_integrable weights t u
  have hpt : ∀ w : ℝ, (v * ((Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I))).re =
      Real.exp (t * w) * (v * Complex.exp ((u * w : ℝ) * I)).re := fun w => by
    rw [show v * ((Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I)) =
      (Real.exp (t * w) : ℂ) * (v * Complex.exp ((u * w : ℝ) * I)) by ring]
    exact Complex.re_ofReal_mul _ _
  have reInt : (∫ w, v * ((Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I)) ∂μ).re =
      ∫ w, (v * ((Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I))).re ∂μ := by
    have := integral_re (Fi.const_mul v)
    simp only [RCLike.re_to_complex] at this
    exact this.symm
  -- `‖N‖ = ∫ e^{tw} Re(v e^{iuw})`
  have reN : ‖N‖ = ∫ w, Real.exp (t * w) * (v * Complex.exp ((u * w : ℝ) * I)).re ∂μ := by
    have e1 : (‖N‖ : ℂ) = ∫ w, v * ((Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I)) ∂μ := by
      rw [integral_const_mul, ← hvN]; rfl
    have e2 := congrArg Complex.re e1
    simp only [Complex.ofReal_re] at e2
    rw [e2, reInt]
    exact integral_congr_ae (ae_of_all _ fun w => hpt w)
  have unit : ∀ w : ℝ, ‖v * Complex.exp ((u * w : ℝ) * I)‖ = 1 := fun w => by
    rw [norm_mul, hv, Complex.norm_exp_ofReal_mul_I, one_mul]
  have re_le : ∀ w : ℝ, (v * Complex.exp ((u * w : ℝ) * I)).re ≤ 1 := fun w =>
    (Complex.re_le_norm _).trans (unit w).le
  set h : ℝ → ℝ := fun w => Real.exp (t * w) * (1 - (v * Complex.exp ((u * w : ℝ) * I)).re)
  have h0 : ∀ w, 0 ≤ h w := fun w =>
    mul_nonneg (Real.exp_pos _).le (by linarith [re_le w])
  have reI : Integrable (fun w => Real.exp (t * w) * (v * Complex.exp ((u * w : ℝ) * I)).re) μ := by
    have := (Fi.const_mul v).re
    exact this.congr (ae_of_all _ fun w => by simp only [RCLike.re_to_complex]; exact hpt w)
  have hi : Integrable h μ := by
    have := (exp_tilt_integrable weights t).sub reI
    refine this.congr (ae_of_all _ fun w => ?_)
    simp only [h, Pi.sub_apply]; ring
  have gap : tiltNorm ν t - ‖N‖ = ∫ w, h w ∂μ := by
    rw [reN]; unfold tiltNorm
    rw [← integral_sub (exp_tilt_integrable weights t) reI]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [h]; ring
  have pos : 0 < ∫ w, h w ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae (ae_of_all _ h0) hi]
    have bad := countable_null hac (phase_set_countable hu ((starRingEnd ℂ) v))
    have sub : {w : ℝ | Complex.exp ((u * w : ℝ) * I) = (starRingEnd ℂ) v}ᶜ ⊆ Function.support h := by
      intro w hw hzero
      apply hw
      simp only [Function.mem_support, not_not, h] at hzero
      have hre : (v * Complex.exp ((u * w : ℝ) * I)).re = 1 := by
        have := mul_eq_zero.mp hzero
        rcases this with h1 | h1
        · exact absurd h1 (Real.exp_pos _).ne'
        · linarith
      have one := eq_one_of_norm_re (unit w) hre
      have hvv : v * (starRingEnd ℂ) v = 1 := by
        rw [Complex.mul_conj', hv]; simp
      have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv; exact zero_ne_one hv
      simp only [Set.mem_setOf_eq]
      apply mul_left_cancel₀ hv0
      rw [one, hvv]
    have : μ {w : ℝ | Complex.exp ((u * w : ℝ) * I) = (starRingEnd ℂ) v}ᶜ = 1 := by
      rw [measure_compl _ (measure_ne_top _ _), bad, measure_univ]; simp
      exact (measurableSet_eq_fun (Complex.measurable_exp.comp ((Complex.continuous_ofReal.measurable.comp
        (measurable_const.mul measurable_id)).mul measurable_const)) measurable_const)
    calc (0 : ENNReal) < 1 := one_pos
      _ = _ := this.symm
      _ ≤ _ := measure_mono sub
  linarith

/-- Lipschitz dependence of the tilted transform on the tilt. -/
theorem tiltedCF_lipschitz (ν : ProbabilityMeasure ℝ) {B T t s : ℝ} (weights : weightClass ν B)
    (hs : |s| ≤ T) (hts : |t - s| * B ≤ 1) (u : ℝ) :
    ‖tiltedCF ν t u - tiltedCF ν s u‖ ≤ 2 * Real.exp (T * B) * B * |t - s| := by
  have hB : 0 ≤ B := by
    by_contra hB; push_neg at hB
    have : ∀ᵐ w ∂(ν : Measure ℝ), False :=
      (weight_support weights).mono fun w hw => by linarith [abs_nonneg w]
    have h0 : (ν : Measure ℝ) = 0 := by simpa using this
    have h1 := measure_univ (μ := (ν : Measure ℝ)); rw [h0] at h1; simp at h1
  unfold tiltedCF
  rw [← integral_sub (tiltedCF_integrable weights t u) (tiltedCF_integrable weights s u)]
  have hT : 0 ≤ T := (abs_nonneg s).trans hs
  have := norm_integral_le_of_norm_le_const (μ := (ν : Measure ℝ))
    (C := 2 * Real.exp (T * B) * B * |t - s|)
    (f := fun w => (Real.exp (t * w) : ℂ) * Complex.exp ((u * w : ℝ) * I) -
      (Real.exp (s * w) : ℂ) * Complex.exp ((u * w : ℝ) * I))
    ((weight_support weights).mono fun w hw => by
      beta_reduce
      rw [← sub_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have e : Real.exp (t * w) - Real.exp (s * w) = Real.exp (s * w) * (Real.exp ((t - s) * w) - 1) := by
        rw [mul_sub, ← Real.exp_add]; ring_nf
      rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
      have small : |(t - s) * w| ≤ 1 := by
        rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hw (abs_nonneg _)).trans hts
      have h1 := Real.abs_exp_sub_one_le small
      have h2 : Real.exp (s * w) ≤ Real.exp (T * B) := by
        apply Real.exp_le_exp.mpr
        calc s * w ≤ |s * w| := le_abs_self _
          _ = |s| * |w| := abs_mul _ _
          _ ≤ T * B := mul_le_mul hs hw (abs_nonneg _) hT
      have h3 : |(t - s) * w| ≤ |t - s| * B := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      calc Real.exp (s * w) * |Real.exp ((t - s) * w) - 1| ≤ Real.exp (T * B) * (2 * |(t - s) * w|) :=
            mul_le_mul h2 h1 (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (T * B) * (2 * (|t - s| * B)) := by gcongr
        _ = _ := by ring)
  simpa using this

/-- **Riemann–Lebesgue** for the tilted multiplier transform under (M). -/
theorem tiltedCF_tendsto (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (t : ℝ) :
    Filter.Tendsto (fun u => tiltedCF ν t u) (Filter.cocompact ℝ) (nhds 0) := by
  set f : ℝ → ℂ := fun x => (((ν : Measure ℝ).rnDeriv volume x).toReal : ℂ) * (Real.exp (t * x) : ℂ)
  have RL := Real.tendsto_integral_exp_smul_cocompact f
  have hc : (-(1 / (2 * π)) : ℝ) ≠ 0 := by
    have := Real.pi_pos; intro h; field_simp at h
  have comp := RL.comp (Filter.tendsto_cocompact_mul_left₀ hc)
  refine comp.congr fun u => ?_
  simp only [Function.comp_apply]
  unfold tiltedCF
  rw [← integral_rnDeriv_smul hac]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [f, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, Complex.real_smul]
  have e : (2 * π * -(x * (-(1 / (2 * π)) * u)) : ℝ) = u * x := by
    field_simp; ring
  rw [e]; ring

/-- Uniform smallness at large frequencies over bounded tilts. -/
theorem tiltedCF_uniform_large (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T ε : ℝ} (hT : 0 ≤ T) (hε : 0 < ε) :
    ∃ U : ℝ, ∀ t, |t| ≤ T → ∀ u, U ≤ |u| → ‖tiltedCF ν t u‖ ≤ ε := by
  -- grid spacing
  set h := min (1 / B) (ε / (4 * Real.exp (T * B) * B)) with hh
  have hpos : 0 < h := lt_min (by positivity) (by positivity)
  obtain ⟨S, hS, Sfin, cover⟩ := finite_cover_balls_of_compact (isCompact_Icc (a := -T) (b := T)) hpos
  have ev : ∀ s ∈ S, ∀ᶠ u in Filter.cocompact ℝ, ‖tiltedCF ν s u‖ < ε / 2 := fun s _ =>
    (tiltedCF_tendsto ν weights hac s).norm.eventually (gt_mem_nhds (by simpa using half_pos hε))
  have evall := (Filter.eventually_all_finite Sfin).mpr ev
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
    Filter.eventually_atTop] at evall
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := evall
  refine ⟨max |a| |b| + 1, fun t ht u hu => ?_⟩
  have htI : t ∈ Set.Icc (-T) T := abs_le.mp ht
  obtain ⟨s, hs, hts⟩ := Set.mem_iUnion₂.mp (cover htI)
  have hsI := hS hs
  have hsT : |s| ≤ T := abs_le.mpr hsI
  have hdist : |t - s| < h := by rw [← Real.dist_eq]; exact hts
  have hsmall : ‖tiltedCF ν s u‖ < ε / 2 := by
    rcases le_or_lt 0 u with hu0 | hu0
    · apply hb u _ s hs
      have := le_abs_self b; rw [abs_of_nonneg hu0] at hu
      linarith [le_max_right |a| |b|]
    · apply ha u _ s hs
      have := neg_abs_le a; rw [abs_of_neg hu0] at hu
      linarith [le_max_left |a| |b|]
  have lip := tiltedCF_lipschitz ν weights hsT
    ((mul_le_mul_of_nonneg_right hdist.le hB.le).trans
      ((mul_le_mul_of_nonneg_right (min_le_left _ _) hB.le).trans (by field_simp))) u
  have hl : 2 * Real.exp (T * B) * B * |t - s| ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_left (hdist.le.trans (min_le_right _ _))
      (by positivity : (0 : ℝ) ≤ 2 * Real.exp (T * B) * B)
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  have tri := norm_le_insert' (tiltedCF ν t u) (tiltedCF ν s u)
  linarith

theorem tiltNorm_lower (ν : ProbabilityMeasure ℝ) {B T t : ℝ} (weights : weightClass ν B)
    (ht : |t| ≤ T) (hB : 0 ≤ B) : Real.exp (-(T * B)) ≤ tiltNorm ν t := by
  unfold tiltNorm
  have : ∀ᵐ w ∂(ν : Measure ℝ), Real.exp (-(T * B)) ≤ Real.exp (t * w) :=
    (weight_support weights).mono fun w hw => by
      apply Real.exp_le_exp.mpr
      have : |t * w| ≤ T * B := by
        rw [abs_mul]; exact mul_le_mul ht hw (abs_nonneg _) ((abs_nonneg t).trans ht)
      linarith [neg_abs_le (t * w)]
  calc Real.exp (-(T * B)) = ∫ _w, Real.exp (-(T * B)) ∂(ν : Measure ℝ) := by simp
    _ ≤ _ := integral_mono_ae (integrable_const _) (exp_tilt_integrable weights t) this

theorem tiltedCF_continuousOn (ν : ProbabilityMeasure ℝ) {B T : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) :
    ContinuousOn (fun q : ℝ × ℝ => tiltedCF ν q.1 q.2) (Set.Icc (-T) T ×ˢ Set.univ) := by
  unfold tiltedCF
  apply continuousOn_of_dominated (bound := fun _ => Real.exp (T * B))
  · intro q _; exact (tiltedCF_integrable weights q.1 q.2).aestronglyMeasurable
  · intro q hq
    have ht : |q.1| ≤ T := abs_le.mpr (Set.mem_prod.mp hq).1
    refine (weight_support weights).mono fun w hw => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc q.1 * w ≤ |q.1 * w| := le_abs_self _
      _ = |q.1| * |w| := abs_mul _ _
      _ ≤ T * B := mul_le_mul ht hw (abs_nonneg _) ((abs_nonneg _).trans ht)
  · exact integrable_const _
  · refine ae_of_all _ fun w => Continuous.continuousOn ?_
    fun_prop

theorem tiltNorm_continuous (ν : ProbabilityMeasure ℝ) {B T : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) : ContinuousOn (fun t => tiltNorm ν t) (Set.Icc (-T) T) := by
  unfold tiltNorm
  apply continuousOn_of_dominated (bound := fun _ => Real.exp (T * B))
  · intro t _; exact (exp_tilt_integrable weights t).aestronglyMeasurable
  · intro t ht
    have ht' : |t| ≤ T := abs_le.mpr ht
    refine (weight_support weights).mono fun w hw => ?_
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc t * w ≤ |t * w| := le_abs_self _
      _ = |t| * |w| := abs_mul _ _
      _ ≤ T * B := mul_le_mul ht' hw (abs_nonneg _) ((abs_nonneg _).trans ht')
  · exact integrable_const _
  · exact ae_of_all _ fun w => by fun_prop

/-- **The uniform characteristic-function deficit under (M).** For tilts `|t| ≤ T` and frequencies
`|u| ≥ u₀ > 0`, `‖E[e^{tW} e^{iuW}]‖ ≤ (1 - δ) E e^{tW}` with one `δ > 0`. This is the deficit
`δ` used for the high band of Lemma 8.11.1. -/
theorem tiltedCF_deficit (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T u₀ : ℝ} (hT : 0 ≤ T) (hu₀ : 0 < u₀) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ ∀ t, |t| ≤ T → ∀ u, u₀ ≤ |u| →
      ‖tiltedCF ν t u‖ ≤ (1 - δ) * tiltNorm ν t := by
  obtain ⟨U, hU⟩ := tiltedCF_uniform_large ν weights hac hB hT
    (half_pos (Real.exp_pos (-(T * B))))
  set K : Set (ℝ × ℝ) := Set.Icc (-T) T ×ˢ (Set.Icc (-U) (-u₀) ∪ Set.Icc u₀ U)
  have Kc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.union isCompact_Icc)
  have Ksub : K ⊆ Set.Icc (-T) T ×ˢ Set.univ := Set.prod_mono le_rfl (Set.subset_univ _)
  set φ : ℝ × ℝ → ℝ := fun q => ‖tiltedCF ν q.1 q.2‖ / tiltNorm ν q.1
  have φc : ContinuousOn φ K := by
    apply ContinuousOn.div
    · exact ((tiltedCF_continuousOn ν weights hB.le).mono Ksub).norm
    · exact (tiltNorm_continuous ν weights hB.le).comp continuousOn_fst
        (fun q hq => (Set.mem_prod.mp hq).1)
    · intro q hq; exact (tiltNorm_pos ν q.1 weights).ne'
  -- the maximum of `φ` on `K` is below one
  obtain ⟨m, hm1, hmK⟩ : ∃ m : ℝ, m < 1 ∧ ∀ q ∈ K, φ q ≤ m := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨0, one_pos, fun q hq => by rw [hK] at hq; exact absurd hq (Set.not_mem_empty _)⟩
    obtain ⟨q₀, hq₀, hmax⟩ := Kc.exists_isMaxOn hK φc
    refine ⟨φ q₀, ?_, fun q hq => hmax hq⟩
    have hu : q₀.2 ≠ 0 := by
      rcases (Set.mem_prod.mp hq₀).2 with h | h
      · exact (lt_of_le_of_lt h.2 (neg_lt_zero.mpr hu₀)).ne
      · exact (lt_of_lt_of_le hu₀ h.1).ne'
    rw [div_lt_one (tiltNorm_pos ν q₀.1 weights)]
    exact tiltedCF_lt ν weights hac q₀.1 hu
  refine ⟨min (1 - m) (1 / 2), lt_min (by linarith) (by norm_num), min_le_right _ _,
    fun t ht u hu => ?_⟩
  have Zpos := tiltNorm_pos ν t weights
  have hδ : 1 - min (1 - m) (1 / 2) ≥ max m (1 / 2) := by
    rcases le_total (1 - m) (1 / 2) with h | h
    · rw [min_eq_left h]; simp; linarith
    · rw [min_eq_right h]; simp; constructor <;> linarith
  rcases le_or_lt U |u| with hlarge | hsmall
  · have h1 := hU t ht u hlarge
    have h2 := tiltNorm_lower ν weights ht hB.le
    calc ‖tiltedCF ν t u‖ ≤ Real.exp (-(T * B)) / 2 := h1
      _ ≤ (1 / 2) * tiltNorm ν t := by linarith
      _ ≤ max m (1 / 2) * tiltNorm ν t := mul_le_mul_of_nonneg_right (le_max_right _ _) Zpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ Zpos.le
  · have hq : (t, u) ∈ K := by
      refine Set.mem_prod.mpr ⟨abs_le.mp ht, ?_⟩
      rcases le_or_lt 0 u with h0 | h0
      · right; rw [abs_of_nonneg h0] at hu hsmall; exact ⟨hu, hsmall.le⟩
      · left; rw [abs_of_neg h0] at hu hsmall; constructor <;> linarith
    have := hmK _ hq
    simp only [φ] at this
    rw [div_le_iff₀ Zpos] at this
    calc ‖tiltedCF ν t u‖ ≤ m * tiltNorm ν t := this
      _ ≤ max m (1 / 2) * tiltNorm ν t := mul_le_mul_of_nonneg_right (le_max_left _ _) Zpos.le
      _ ≤ _ := mul_le_mul_of_nonneg_right hδ Zpos.le

theorem norm_rowTransform_le_one' (ν : ProbabilityMeasure ℝ) (t u : ℝ) :
    ‖rowTransform ν t u‖ ≤ 1 := by
  show ‖tiltedCF ν t u / (tiltNorm ν t : ℂ)‖ ≤ 1
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  have Z0 : 0 ≤ tiltNorm ν t := integral_nonneg fun _ => (Real.exp_pos _).le
  rcases eq_or_lt_of_le Z0 with hZ | hZ
  · rw [← hZ]; simp
  rw [abs_of_pos hZ, div_le_one hZ]
  unfold tiltedCF tiltNorm
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  simp only
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

theorem rowTransform_eq (ν : ProbabilityMeasure ℝ) (t u : ℝ) :
    rowTransform ν t u = tiltedCF ν t u / (tiltNorm ν t : ℂ) := rfl

/-- **One-row damping on all frequencies under (M).** With `u₀ = π/(2B)` there is `c > 0` such
that `‖φ_t(u)‖² ≤ exp(-c min(u², u₀²))` for all tilts `|t| ≤ T`. -/
theorem row_damping_all (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ t, |t| ≤ T → ∀ u,
      ‖rowTransform ν t u‖ ^ 2 ≤ Real.exp (-(c * min (u ^ 2) ((π / (2 * B)) ^ 2))) := by
  set u₀ := π / (2 * B) with hu₀
  have hu₀p : 0 < u₀ := by positivity
  obtain ⟨δ, hδ, hδ2, hdef⟩ := tiltedCF_deficit ν weights hac hB hT hu₀p
  set c₁ := 4 / π ^ 2 * Real.exp (-4 * (T * B))
  refine ⟨min c₁ (δ / u₀ ^ 2), lt_min (by positivity) (by positivity), fun t ht u => ?_⟩
  set c := min c₁ (δ / u₀ ^ 2)
  rcases le_or_lt |u| u₀ with hsmall | hlarge
  · -- local band: `multiplier_damping`
    have freq : |u| * (2 * B) ≤ π := by
      calc |u| * (2 * B) ≤ u₀ * (2 * B) := mul_le_mul_of_nonneg_right hsmall (by positivity)
        _ = π := by rw [hu₀]; field_simp
    have md := multiplier_damping ν weights (t := t) freq
    rw [← rowTransform_sq ν weights] at md
    have hmin : min (u ^ 2) (u₀ ^ 2) = u ^ 2 := min_eq_left (by
      rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg _) hsmall 2)
    rw [hmin]
    have hc : c ≤ 4 / π ^ 2 * Real.exp (-4 * (|t| * B)) := by
      refine (min_le_left _ _).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right ht hB.le]
    have := Real.add_one_le_exp (-(c * u ^ 2))
    nlinarith [mul_le_mul_of_nonneg_right hc (sq_nonneg u)]
  · -- high band: the deficit
    have hd := hdef t ht u hlarge.le
    have Zpos := tiltNorm_pos ν t weights
    have hr : ‖rowTransform ν t u‖ ≤ 1 - δ := by
      rw [rowTransform_eq, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Zpos,
        div_le_iff₀ Zpos]
      exact hd
    have hmin : min (u ^ 2) (u₀ ^ 2) = u₀ ^ 2 := min_eq_right (by
      rw [← sq_abs u]; exact pow_le_pow_left₀ hu₀p.le hlarge.le 2)
    rw [hmin]
    have hc : c * u₀ ^ 2 ≤ δ := by
      calc c * u₀ ^ 2 ≤ δ / u₀ ^ 2 * u₀ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
        _ = δ := by field_simp
    have h1 : ‖rowTransform ν t u‖ ^ 2 ≤ 1 - δ := by
      have := pow_le_pow_left₀ (norm_nonneg _) hr 2
      nlinarith
    have := Real.add_one_le_exp (-δ)
    have : Real.exp (-δ) ≤ Real.exp (-(c * u₀ ^ 2)) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- **Lemma 8.11.1, the transform bound on all bands.** If the retained rows `S` carry the Gram
lower bound `Σ_{i∈S} uᵢ² ≥ G E` and the row bound `uᵢ² ≤ A² E/n` (`E = ‖y‖²`) with tilts
`|tᵢ| ≤ T` on `S`, then `‖φ(y)‖² ≤ exp(-c G min(E, u₀² n/A²))`. This is the factor
`exp{-c min(‖y‖², n/(1+k)⁴)}` of the lemma (with `A ≲ (1+k)²` on the retained rows). -/
theorem fitted_transform_all_bands (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (t u : Vec n) (S : Finset (Fin n)) {G A E : ℝ},
      0 < A → 0 ≤ E → 0 < n → (∀ i ∈ S, |t i| ≤ T) → G * E ≤ ∑ i ∈ S, u i ^ 2 →
      (∀ i ∈ S, u i ^ 2 ≤ A ^ 2 * E / n) →
      ‖fittedTransform ν t u‖ ^ 2 ≤
        Real.exp (-(c * (G * min E ((π / (2 * B)) ^ 2 * n / A ^ 2)))) := by
  obtain ⟨c, hc, hrow⟩ := row_damping_all ν weights hac hB hT
  refine ⟨c, hc, fun {n} t u S G A E hA hE hn hT' hG hmax => ?_⟩
  set u₀ := π / (2 * B)
  rw [fittedTransform_eq_product, norm_prod, ← prod_pow]
  -- rows outside `S` contribute at most one
  have split : ∏ i, ‖rowTransform ν (t i) (u i)‖ ^ 2 ≤ ∏ i ∈ S, ‖rowTransform ν (t i) (u i)‖ ^ 2 := by
    rw [← prod_mul_prod_compl S]
    have : ∏ i ∈ Sᶜ, ‖rowTransform ν (t i) (u i)‖ ^ 2 ≤ 1 :=
      prod_le_one (fun i _ => by positivity) fun i _ => by
        have := norm_rowTransform_le_one' ν (t i) (u i)
        nlinarith [norm_nonneg (rowTransform ν (t i) (u i))]
    have h0 : 0 ≤ ∏ i ∈ S, ‖rowTransform ν (t i) (u i)‖ ^ 2 := prod_nonneg fun i _ => by positivity
    nlinarith
  refine split.trans ?_
  calc ∏ i ∈ S, ‖rowTransform ν (t i) (u i)‖ ^ 2 ≤
        ∏ i ∈ S, Real.exp (-(c * min (u i ^ 2) (u₀ ^ 2))) :=
        prod_le_prod (fun i _ => by positivity) fun i hi => hrow (t i) (hT' i hi) (u i)
    _ = Real.exp (-(c * ∑ i ∈ S, min (u i ^ 2) (u₀ ^ 2))) := by
        rw [← Real.exp_sum]; congr 1; rw [mul_sum, ← sum_neg_distrib]
    _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        apply neg_le_neg
        apply mul_le_mul_of_nonneg_left _ hc.le
        -- `min(uᵢ², u₀²) ≥ uᵢ² · min(1, u₀² n/(A² E))`
        rcases eq_or_lt_of_le hE with hE0 | hEp
        · rw [← hE0, min_eq_left (by positivity), mul_zero]
          exact sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _)
        set r := min 1 (u₀ ^ 2 * n / (A ^ 2 * E))
        have hr0 : 0 ≤ r := le_min zero_le_one (by positivity)
        have each : ∀ i ∈ S, r * u i ^ 2 ≤ min (u i ^ 2) (u₀ ^ 2) := by
          intro i hi
          apply le_min
          · exact (mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _))
          · have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
            calc r * u i ^ 2 ≤ u₀ ^ 2 * n / (A ^ 2 * E) * (A ^ 2 * E / n) :=
                  mul_le_mul (min_le_right _ _) (hmax i hi) (sq_nonneg _) (by positivity)
              _ = u₀ ^ 2 := by field_simp
        have sum1 : r * (G * E) ≤ ∑ i ∈ S, min (u i ^ 2) (u₀ ^ 2) := by
          calc r * (G * E) ≤ r * ∑ i ∈ S, u i ^ 2 := mul_le_mul_of_nonneg_left hG hr0
            _ = ∑ i ∈ S, r * u i ^ 2 := mul_sum _ _ _
            _ ≤ _ := sum_le_sum each
        have hmin : G * min E (u₀ ^ 2 * n / A ^ 2) ≤ r * (G * E) ∨ G < 0 := by
          rcases lt_or_le G 0 with hG0 | hG0
          · right; exact hG0
          left
          have : min E (u₀ ^ 2 * n / A ^ 2) = r * E := by
            simp only [r]
            rw [min_mul_of_nonneg _ _ hEp.le, one_mul]
            congr 1; field_simp; ring
          rw [this]; ring_nf; exact le_refl _
        rcases hmin with h | hG0
        · exact h.trans sum1
        · have : G * min E (u₀ ^ 2 * n / A ^ 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg hG0.le (le_min hEp.le (by positivity))
          exact this.trans (sum_nonneg fun i _ => le_min (sq_nonneg _) (sq_nonneg _))

end Section811
end OrdinaryWildThreeHalves
