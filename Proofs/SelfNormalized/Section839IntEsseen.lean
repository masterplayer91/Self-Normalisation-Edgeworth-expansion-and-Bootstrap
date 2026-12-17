/-
  Esseen's concentration inequality via the Fejér kernel.
  `fejer T y = ∫_{-T}^{T} (1 - |t|/T) cos(t y) dt = 2(1 - cos(T y))/(T y²)` (and `T` at `y = 0`).
  For a probability measure `μ` on `ℝ`:
  `μ{|x - b| ≤ 1/T} ≤ (48/43) (1/T) ∫_{-T}^{T} ‖∫ e^{itx} dμ‖ dt`.
-/
import SelfNormalized.Section838StripNorm
set_option maxHeartbeats 3000000

noncomputable section

open MeasureTheory Real intervalIntegral

namespace OrdinaryWildThreeHalves
namespace Section813

/-- The Fejér kernel. -/
def fejer (T y : ℝ) : ℝ := ∫ t in (-T)..T, (1 - |t| / T) * cos (t * y)

theorem fejer_right {T y : ℝ} (hT : 0 < T) (hy : y ≠ 0) :
    (∫ t in (0:ℝ)..T, (1 - |t| / T) * cos (t * y)) = (1 - cos (T * y)) / (T * y ^ 2) := by
  have hcongr : (∫ t in (0:ℝ)..T, (1 - |t| / T) * cos (t * y)) =
      ∫ t in (0:ℝ)..T, (1 - t / T) * cos (t * y) := by
    refine integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    simp only [abs_of_nonneg ht.1]
  rw [hcongr]
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) T, HasDerivAt
      (fun t => (1 - t / T) * sin (t * y) / y - cos (t * y) / (T * y ^ 2))
      ((1 - t / T) * cos (t * y)) t := by
    intro t _
    have h1 : HasDerivAt (fun t => t * y) y t := by simpa using (hasDerivAt_id t).mul_const y
    have hs := (Real.hasDerivAt_sin (t * y)).comp t h1
    have hc := (Real.hasDerivAt_cos (t * y)).comp t h1
    have hl : HasDerivAt (fun t => 1 - t / T) (-(1 / T)) t := by
      simpa using ((hasDerivAt_id t).div_const T).const_sub 1
    have := ((hl.mul hs).div_const y).sub (hc.div_const (T * y ^ 2))
    convert this using 1
    field_simp; ring
  rw [integral_eq_sub_of_hasDerivAt hd]
  · simp only [zero_mul, sin_zero, mul_zero, zero_div, cos_zero, div_self hT.ne', sub_self]
    field_simp; ring
  · apply Continuous.intervalIntegrable
    exact (continuous_const.sub (continuous_id.div_const T)).mul
      (continuous_cos.comp (continuous_id.mul continuous_const))

theorem fejer_sym (T y : ℝ) :
    (∫ t in (-T)..0, (1 - |t| / T) * cos (t * y)) =
      ∫ t in (0:ℝ)..T, (1 - |t| / T) * cos (t * y) := by
  have := intervalIntegral.integral_comp_neg (a := 0) (b := T)
    (fun t => (1 - |t| / T) * cos (t * y))
  simp only [neg_zero, abs_neg, neg_mul, cos_neg] at this
  exact this.symm

theorem fejer_eq {T y : ℝ} (hT : 0 < T) (hy : y ≠ 0) :
    fejer T y = 2 * (1 - cos (T * y)) / (T * y ^ 2) := by
  have hi : IntervalIntegrable (fun t => (1 - |t| / T) * cos (t * y)) volume (-T) 0 :=
    ((continuous_const.sub (continuous_abs.div_const T)).mul
      (continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => (1 - |t| / T) * cos (t * y)) volume 0 T :=
    ((continuous_const.sub (continuous_abs.div_const T)).mul
      (continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  unfold fejer
  rw [← integral_add_adjacent_intervals hi hi2, fejer_sym, fejer_right hT hy]
  ring

theorem fejer_zero {T : ℝ} (hT : 0 < T) : fejer T 0 = T := by
  have hi : IntervalIntegrable (fun t => (1 - |t| / T) * cos (t * 0)) volume (-T) 0 :=
    ((continuous_const.sub (continuous_abs.div_const T)).mul
      (continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t => (1 - |t| / T) * cos (t * 0)) volume 0 T :=
    ((continuous_const.sub (continuous_abs.div_const T)).mul
      (continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
  unfold fejer
  rw [← integral_add_adjacent_intervals hi hi2, fejer_sym]
  have : (∫ t in (0:ℝ)..T, (1 - |t| / T) * cos (t * 0)) = ∫ t in (0:ℝ)..T, (1 - t / T) := by
    refine integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hT.le] at ht
    simp [abs_of_nonneg ht.1]
  have h2 : (∫ t in (0:ℝ)..T, (1 - t / T)) = T / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ => (1:ℝ)) (g := fun t => t / T)
      intervalIntegrable_const ((continuous_id.div_const T).intervalIntegrable _ _)]
    simp only [intervalIntegral.integral_const, intervalIntegral.integral_div, integral_id, smul_eq_mul]
    field_simp; ring
  rw [this, h2]; ring

theorem fejer_nonneg {T : ℝ} (hT : 0 < T) (y : ℝ) : 0 ≤ fejer T y := by
  rcases eq_or_ne y 0 with rfl | hy
  · rw [fejer_zero hT]; exact hT.le
  · rw [fejer_eq hT hy]
    have : 0 ≤ 1 - cos (T * y) := by linarith [cos_le_one (T * y)]
    positivity

theorem fejer_lower {T y : ℝ} (hT : 0 < T) (hy : |y| ≤ 1 / T) : 43 * T / 48 ≤ fejer T y := by
  rcases eq_or_ne y 0 with rfl | hy0
  · rw [fejer_zero hT]; linarith
  · rw [fejer_eq hT hy0]
    set z := T * y
    have hz : |z| ≤ 1 := by
      rw [abs_mul, abs_of_pos hT]
      calc T * |y| ≤ T * (1 / T) := mul_le_mul_of_nonneg_left hy hT.le
        _ = 1 := by field_simp
    have hb := Real.cos_bound hz
    have hz2 : z ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg z]
    have h4 : |z| ^ 4 = z ^ 2 * z ^ 2 := by rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]; ring
    have hc : 43 / 96 * z ^ 2 ≤ 1 - cos z := by
      have := (abs_sub_le_iff.mp hb).1
      rw [h4] at this
      nlinarith [sq_nonneg z]
    have hyz : T * y ^ 2 = z ^ 2 / T := by simp only [z]; field_simp; ring
    have hz0 : 0 < z ^ 2 := by
      have : z ≠ 0 := mul_ne_zero hT.ne' hy0
      positivity
    rw [hyz, le_div_iff₀ (div_pos hz0 hT)]
    have : 43 * T / 48 * (z ^ 2 / T) = 2 * (43 / 96 * z ^ 2) := by field_simp; ring
    rw [this]; linarith

theorem fejer_continuous {T : ℝ} : Continuous fun y => fejer T y := by
  unfold fejer
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y t => (1 - |t| / T) * cos (t * y))
    ((continuous_const.sub (continuous_abs.comp continuous_snd |>.div_const T)).mul
      (continuous_cos.comp (continuous_snd.mul continuous_fst))) (-T) T

/-- **Esseen's concentration inequality.** -/
theorem esseen_concentration (μ : Measure ℝ) [IsProbabilityMeasure μ] {T : ℝ} (hT : 0 < T)
    (b : ℝ) :
    μ.real {x | |x - b| ≤ 1 / T} ≤
      48 / (43 * T) * ∫ t in (-T)..T, ‖∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ‖ := by
  set φ : ℝ → ℂ := fun t => ∫ x, Complex.exp (↑(t * x) * Complex.I) ∂μ with hφ
  -- continuity of φ
  have hφc : Continuous φ := by
    refine continuous_of_dominated (bound := fun _ => (1:ℝ)) (fun t => ?_) (fun t => ?_)
      (integrable_const _) (Filter.Eventually.of_forall fun x => ?_)
    · exact (Continuous.cexp ((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).mul continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I]
    · exact Continuous.cexp ((Complex.continuous_ofReal.comp
        (continuous_id.mul continuous_const)).mul continuous_const)
  -- the kernel average
  set F : ℝ → ℝ → ℝ := fun x t => (1 - |t| / T) * cos (t * (x - b)) with hF
  have hFc : Continuous (Function.uncurry F) :=
    (continuous_const.sub (continuous_abs.comp continuous_snd |>.div_const T)).mul
      (continuous_cos.comp (continuous_snd.mul (continuous_fst.sub continuous_const)))
  set ν := (volume : Measure ℝ).restrict (Set.Ioc (-T) T)
  haveI : IsFiniteMeasure ν := by
    refine ⟨?_⟩; simp only [ν, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Ioc]; exact ENNReal.ofReal_lt_top
  have hFb : ∀ x t, t ∈ Set.Ioc (-T) T → |F x t| ≤ 1 := by
    intro x t ht
    simp only [hF, abs_mul]
    have h1 : |1 - |t| / T| ≤ 1 := by
      have : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      rw [abs_le]; constructor
      · have : |t| / T ≤ 1 := (div_le_one hT).mpr this
        linarith
      · have : 0 ≤ |t| / T := by positivity
        linarith
    calc |1 - |t| / T| * |cos (t * (x - b))| ≤ 1 * 1 :=
          mul_le_mul h1 (abs_cos_le_one _) (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  have hint : Integrable (Function.uncurry F) (μ.prod ν) := by
    refine Integrable.mono' (integrable_const 1) hFc.aestronglyMeasurable ?_
    have : ∀ᵐ q ∂(μ.prod ν), q.2 ∈ Set.Ioc (-T) T := by
      have h0 : ∀ᵐ t ∂ν, t ∈ Set.Ioc (-T) T :=
        ae_restrict_mem (μ := (volume : Measure ℝ)) (s := Set.Ioc (-T) T) measurableSet_Ioc
      exact (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae h0
    filter_upwards [this] with q hq
    rw [Real.norm_eq_abs]; exact hFb q.1 q.2 hq
  have hswap := integral_integral_swap hint
  -- left side: kernel lower bound
  have hfe : ∀ x, fejer T (x - b) = ∫ t, F x t ∂ν := by
    intro x
    unfold fejer
    rw [intervalIntegral.integral_of_le (by linarith)]
  have hlow : 43 * T / 48 * μ.real {x | |x - b| ≤ 1 / T} ≤ ∫ x, fejer T (x - b) ∂μ := by
    have hmE : MeasurableSet {x : ℝ | |x - b| ≤ 1 / T} :=
      measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
        measurable_const
    have hfi : Integrable (fun x => fejer T (x - b)) μ := by
      refine Integrable.mono' (integrable_const (2 * T))
        (fejer_continuous.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => ?_)
      rw [Real.norm_eq_abs, hfe x]
      calc |∫ t, F x t ∂ν| ≤ ∫ t, |F x t| ∂ν := abs_integral_le_integral_abs
        _ ≤ ∫ _t, (1:ℝ) ∂ν := by
            refine integral_mono_ae ((hint.prod_left_ae.mono fun _ h => h) |> fun _ =>
              (Integrable.mono' (integrable_const 1)
                (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
                ?_).abs) (integrable_const 1) ?_
            · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => by
                rw [Real.norm_eq_abs]; exact hFb x t ht
            · exact (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hFb x t ht
        _ = 2 * T := by
            rw [MeasureTheory.integral_const, smul_eq_mul, mul_one, Measure.real,
              Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioc,
              ENNReal.toReal_ofReal (by linarith)]; ring
    calc 43 * T / 48 * μ.real {x | |x - b| ≤ 1 / T}
        = ∫ x, ({x | |x - b| ≤ 1 / T} : Set ℝ).indicator (fun _ => 43 * T / 48) x ∂μ := by
          rw [integral_indicator_const _ hmE, smul_eq_mul, mul_comm]
      _ ≤ ∫ x, fejer T (x - b) ∂μ := by
          refine integral_mono ((integrable_const _).indicator hmE) hfi fun x => ?_
          by_cases hx : x ∈ {x : ℝ | |x - b| ≤ 1 / T}
          · rw [Set.indicator_of_mem hx]; exact fejer_lower hT hx
          · rw [Set.indicator_of_not_mem hx]; exact fejer_nonneg hT _
  -- right side: each t-slice is at most ‖φ t‖
  have hslice : ∀ t ∈ Set.Ioc (-T) T, ∫ x, F x t ∂μ ≤ ‖φ t‖ := by
    intro t ht
    have hw : 0 ≤ 1 - |t| / T ∧ 1 - |t| / T ≤ 1 := by
      have : |t| ≤ T := abs_le.mpr ⟨ht.1.le, ht.2⟩
      constructor
      · have : |t| / T ≤ 1 := (div_le_one hT).mpr this
        linarith
      · have : 0 ≤ |t| / T := by positivity
        linarith
    have hcosint : Integrable (fun x => Complex.exp (↑(t * (x - b)) * Complex.I)) μ :=
      Integrable.mono' (integrable_const 1) (Continuous.cexp ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).mul
        continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => by rw [Complex.norm_exp_ofReal_mul_I])
    have hre : ∫ x, cos (t * (x - b)) ∂μ =
        (∫ x, Complex.exp (↑(t * (x - b)) * Complex.I) ∂μ).re := by
      have h := integral_re hcosint
      simp only [RCLike.re_to_complex] at h
      rw [← h]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only; rw [Complex.exp_ofReal_mul_I_re])
    have hnorm : ‖∫ x, Complex.exp (↑(t * (x - b)) * Complex.I) ∂μ‖ = ‖φ t‖ := by
      have e : ∀ x : ℝ, Complex.exp (↑(t * (x - b)) * Complex.I) =
          Complex.exp (↑(t * x) * Complex.I) * Complex.exp (↑(-(t * b)) * Complex.I) := by
        intro x; rw [← Complex.exp_add]; congr 1; push_cast; ring
      simp_rw [e]
      rw [MeasureTheory.integral_mul_const, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hcos_le : ∫ x, cos (t * (x - b)) ∂μ ≤ ‖φ t‖ := by
      rw [hre, ← hnorm]; exact Complex.re_le_norm _
    have hcos_abs : |∫ x, cos (t * (x - b)) ∂μ| ≤ ‖φ t‖ := by
      rw [hre, ← hnorm]; exact Complex.abs_re_le_norm _
    simp only [hF]
    rw [MeasureTheory.integral_const_mul]
    have hφ0 : 0 ≤ ‖φ t‖ := norm_nonneg _
    calc (1 - |t| / T) * ∫ x, cos (t * (x - b)) ∂μ ≤ (1 - |t| / T) * ‖φ t‖ :=
          mul_le_mul_of_nonneg_left hcos_le hw.1
      _ ≤ 1 * ‖φ t‖ := mul_le_mul_of_nonneg_right hw.2 hφ0
      _ = ‖φ t‖ := one_mul _
  have hφint : Integrable (fun t => ‖φ t‖) ν :=
    Integrable.mono' (integrable_const 1) (continuous_norm.comp hφc).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_eq_abs, abs_norm]
        calc ‖φ t‖ ≤ ∫ x, ‖Complex.exp (↑(t * x) * Complex.I)‖ ∂μ := norm_integral_le_integral_norm _
          _ = 1 := by
            have : ∀ x : ℝ, ‖Complex.exp (↑(t * x) * Complex.I)‖ = 1 :=
              fun x => Complex.norm_exp_ofReal_mul_I _
            simp only [this, MeasureTheory.integral_const, measureReal_univ_eq_one, smul_eq_mul,
              mul_one])
  have hup : ∫ t, ∫ x, F x t ∂μ ∂ν ≤ ∫ t, ‖φ t‖ ∂ν :=
    integral_mono_ae hint.integral_prod_right hφint
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => hslice t ht)
  have hmain : 43 * T / 48 * μ.real {x | |x - b| ≤ 1 / T} ≤
      ∫ t in (-T)..T, ‖φ t‖ := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    calc _ ≤ ∫ x, fejer T (x - b) ∂μ := hlow
      _ = ∫ x, ∫ t, F x t ∂ν ∂μ := integral_congr_ae (Filter.Eventually.of_forall hfe)
      _ = ∫ t, ∫ x, F x t ∂μ ∂ν := hswap
      _ ≤ _ := hup
  have hpos : 0 < 43 * T / 48 := by positivity
  rw [show 48 / (43 * T) = (43 * T / 48)⁻¹ by field_simp]
  rw [inv_mul_eq_div, le_div_iff₀ hpos, mul_comm]; exact hmain

end Section813
end OrdinaryWildThreeHalves
