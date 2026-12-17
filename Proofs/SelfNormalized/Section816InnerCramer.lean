/-
  A fixed absolutely continuous weight law has a joint Cramér gap for
  (W,W²). Squaring the characteristic function and writing x = y + h turns
  its quadratic phase difference into a linear phase in y. The resulting
  upper bound is independent of the linear frequency u. Riemann–Lebesgue
  at each h ≠ 0 and dominated convergence give decay as |v| tends to infinity.
-/
import SelfNormalized.Section811Quadratic

open MeasureTheory Real Complex Filter Topology

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811
namespace WeightGap

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- Linear Fourier integral against a weighted copy of the law. -/
def lin (μ : Measure ℝ) (g : ℝ → ℝ) (u : ℝ) : ℂ :=
  ∫ y, (g y : ℂ) * Complex.exp ((u * y : ℝ) * I) ∂μ

omit [IsProbabilityMeasure μ] in
theorem lin_bound {g : ℝ → ℝ} (hg : ∀ y, 0 ≤ g y) (u : ℝ) :
    ‖lin μ g u‖ ≤ ∫ y, g y ∂μ := by
  unfold lin
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one, abs_of_nonneg (hg _)]

omit [IsProbabilityMeasure μ] in
theorem lin_cont {g : ℝ → ℝ} (hi : Integrable g μ) (hg : ∀ y, 0 ≤ g y) :
    Continuous (lin μ g) := by
  unfold lin
  apply continuous_of_dominated (bound := g)
  · intro u
    exact hi.ofReal.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · intro u
    refine ae_of_all _ fun y => ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      mul_one, abs_of_nonneg (hg y)]
  · exact hi
  · exact ae_of_all _ fun _ => by fun_prop

theorem lin_decay (hac : μ ≪ volume) (g : ℝ → ℝ) :
    Tendsto (lin μ g) (cocompact ℝ) (𝓝 0) := by
  let f := fun y => (((μ.rnDeriv volume y).toReal : ℂ) * (g y : ℂ))
  have hc : (-(1 / (2 * π)) : ℝ) ≠ 0 := by
    have := Real.pi_pos
    intro h
    field_simp at h
  refine ((Real.tendsto_integral_exp_smul_cocompact f).comp
    (Filter.tendsto_cocompact_mul_left₀ hc)).congr fun u => ?_
  simp only [Function.comp_apply, lin]
  rw [← integral_rnDeriv_smul hac]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [f, Real.fourierChar_apply, Circle.smul_def, smul_eq_mul, Complex.real_smul]
  have e : (2 * π * -(y * (-(1 / (2 * π)) * u)) : ℝ) = u * y := by
    field_simp; ring
  rw [e]; ring

omit [IsProbabilityMeasure μ] in
/-- Equality in the triangle inequality at a nonzero frequency would
concentrate all of a positive density on a countable phase level. -/
theorem lin_strict (hac : μ ≪ volume) {g : ℝ → ℝ} (hi : Integrable g μ)
    (hg : ∀ y, 0 ≤ g y) (hm : 0 < ∫ y, g y ∂μ) {u : ℝ} (hu : u ≠ 0) :
    ‖lin μ g u‖ < ∫ y, g y ∂μ := by
  by_contra! he
  let N := lin μ g u
  have hN : 0 < ‖N‖ := hm.trans_le he
  let v : ℂ := (starRingEnd ℂ) N / (‖N‖ : ℂ)
  have hv : ‖v‖ = 1 := by
    simp only [v, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_norm]
    exact div_self hN.ne'
  have hvN : v * N = (‖N‖ : ℂ) := by
    have hn : (‖N‖ : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    unfold v
    rw [div_mul_eq_mul_div, Complex.conj_mul', div_eq_iff hn]
    ring
  let f := fun y : ℝ => (g y : ℂ) * Complex.exp ((u * y : ℝ) * I)
  have fi : Integrable f μ := by
    refine hi.mono' (hi.ofReal.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))) (ae_of_all _ fun y => ?_)
    simp only [f, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hg y), mul_one, le_refl]
  let r := fun y => (v * f y).re
  have ri : Integrable r μ := (fi.const_mul v).re
  have rint : (∫ y, r y ∂μ) = ‖N‖ := by
    have h := integral_re (fi.const_mul v)
    simp only [RCLike.re_to_complex, integral_const_mul] at h
    change (∫ y, r y ∂μ) = (v * N).re at h
    rw [h, hvN, Complex.ofReal_re]
  have re : ∀ y, r y = g y * (v * Complex.exp ((u * y : ℝ) * I)).re := by
    intro y
    unfold r f
    rw [mul_left_comm, Complex.re_ofReal_mul]
  have unit : ∀ y : ℝ, ‖v * Complex.exp ((u * y : ℝ) * I)‖ = 1 := fun y => by
    rw [norm_mul, hv, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hnn : 0 ≤ᵐ[μ] (fun y => g y - r y) := by
    refine ae_of_all _ fun y => sub_nonneg.mpr ?_
    rw [re]
    exact mul_le_of_le_one_right (hg y) ((Complex.re_le_norm _).trans (unit y).le)
  have hz : (∫ y, g y - r y ∂μ) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub hi ri, rint]
    exact sub_nonpos.mpr he
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (hi.sub ri)).mp hz
  have hoff : ∀ᵐ y ∂μ, Complex.exp ((u * y : ℝ) * I) ≠ (starRingEnd ℂ) v := by
    rw [ae_iff]
    simp only [not_not]
    exact countable_null hac (phase_set_countable hu _)
  have hg0 : g =ᵐ[μ] 0 := by
    filter_upwards [hae, hoff] with y hy hy'
    change g y - r y = 0 at hy
    change g y = 0
    by_contra hne
    rw [re] at hy
    have hr : (v * Complex.exp ((u * y : ℝ) * I)).re = 1 := by
      apply mul_left_cancel₀ hne
      rw [mul_one]
      linarith
    have h1 := eq_one_of_norm_re (unit y) hr
    have hvv : v * (starRingEnd ℂ) v = 1 := by rw [Complex.mul_conj', hv]; simp
    have hv0 : v ≠ 0 := by intro h; rw [h, norm_zero] at hv; exact zero_ne_one hv
    exact hy' (mul_left_cancel₀ hv0 (h1.trans hvv.symm))
  have := integral_congr_ae hg0
  simp only [Pi.zero_apply, integral_zero] at this
  exact hm.ne' this

/-- Density of the first independent copy evaluated at y+h. -/
def dens (μ : Measure ℝ) (h y : ℝ) : ℝ := (μ.rnDeriv volume (h + y)).toReal

theorem dens_nonneg (μ : Measure ℝ) (h y : ℝ) : 0 ≤ dens μ h y := ENNReal.toReal_nonneg

theorem dens_meas (μ : Measure ℝ) : Measurable (Function.uncurry (dens μ)) :=
  ((Measure.measurable_rnDeriv μ volume).comp (measurable_fst.add measurable_snd)).ennreal_toReal

theorem dens_mass (hac : μ ≪ volume) (y : ℝ) : (∫ h, dens μ h y) = 1 := by
  let d := fun x => (μ.rnDeriv volume x).toReal
  change (∫ h, d (h + y)) = 1
  rw [integral_add_right_eq_self]
  simpa [d] using (integral_rnDeriv_smul (f := fun _ => (1 : ℝ)) hac)

theorem dens_int (hac : μ ≪ volume) :
    Integrable (Function.uncurry (dens μ)) (volume.prod μ) := by
  rw [integrable_prod_iff' (dens_meas μ).aestronglyMeasurable]
  simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_of_nonneg (dens_nonneg μ _ _),
    dens_mass hac]
  refine ⟨ae_of_all _ fun y => ?_, integrable_const _⟩
  by_contra h
  have h0 := integral_undef h
  rw [dens_mass hac] at h0
  exact one_ne_zero h0

theorem dens_total (hac : μ ≪ volume) : (∫ h, ∫ y, dens μ h y ∂μ) = 1 := by
  rw [integral_integral_swap (dens_int hac)]
  simp [dens_mass hac]

/-- A majorant for the squared transform, depending only on v. -/
def cap (μ : Measure ℝ) (v : ℝ) : ℝ :=
  ∫ h, ‖lin μ (dens μ h) (2 * h * v)‖

theorem cap_meas (μ : Measure ℝ) [IsProbabilityMeasure μ] (v : ℝ) :
    AEStronglyMeasurable (fun h => ‖lin μ (dens μ h) (2 * h * v)‖) volume := by
  unfold lin
  refine StronglyMeasurable.aestronglyMeasurable (StronglyMeasurable.norm
    (StronglyMeasurable.integral_prod_right ?_))
  exact ((Complex.continuous_ofReal.measurable.comp (dens_meas μ)).mul
    (Continuous.measurable (by fun_prop))).stronglyMeasurable

theorem cap_cont (hac : μ ≪ volume) : Continuous (cap μ) := by
  unfold cap
  apply continuous_of_dominated (bound := fun h => ∫ y, dens μ h y ∂μ)
  · exact cap_meas μ
  · intro v
    refine ae_of_all _ fun h => ?_
    rw [Real.norm_eq_abs, abs_norm]
    exact lin_bound (dens_nonneg μ h) _
  · exact (dens_int hac).integral_prod_left
  · filter_upwards [(dens_int hac).prod_right_ae] with h hi
    exact ((lin_cont hi (dens_nonneg μ h)).comp (continuous_const.mul continuous_id)).norm

theorem cap_decay (hac : μ ≪ volume) : Tendsto (cap μ) (cocompact ℝ) (𝓝 0) := by
  haveI : (cocompact ℝ).IsCountablyGenerated := by
    rw [cocompact_eq_atBot_atTop]
    infer_instance
  have z : (0 : ℝ) = ∫ _h : ℝ, (0 : ℝ) := by simp
  conv_rhs => rw [z]
  unfold cap
  apply tendsto_integral_filter_of_dominated_convergence (fun h => ∫ y, dens μ h y ∂μ)
  · exact Eventually.of_forall (cap_meas μ)
  · refine Eventually.of_forall fun v => ae_of_all _ fun h => ?_
    rw [Real.norm_eq_abs, abs_norm]
    exact lin_bound (dens_nonneg μ h) _
  · exact (dens_int hac).integral_prod_left
  · have hne : ∀ᵐ h : ℝ, h ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hne] with h hh
    have ht := ((lin_decay hac (dens μ h)).comp
      (Filter.tendsto_cocompact_mul_left₀ (by positivity : (2 : ℝ) * h ≠ 0))).norm
    simpa only [Function.comp_def, norm_zero] using ht

theorem cap_lt (hac : μ ≪ volume) {v : ℝ} (hv : v ≠ 0) : cap μ v < 1 := by
  let a := fun h => ∫ y, dens μ h y ∂μ
  let b := fun h => ‖lin μ (dens μ h) (2 * h * v)‖
  have ha : Integrable a := (dens_int hac).integral_prod_left
  have hb : Integrable b := by
    refine ha.mono' (cap_meas μ v) (ae_of_all _ fun h => ?_)
    unfold b
    rw [Real.norm_eq_abs, abs_norm]
    exact lin_bound (dens_nonneg μ h) _
  have hnn : 0 ≤ᵐ[volume] (fun h => a h - b h) :=
    ae_of_all _ fun h => sub_nonneg.mpr (lin_bound (dens_nonneg μ h) _)
  have hm : (∫ h, a h) = 1 := dens_total hac
  by_contra! h
  have h0 : (∫ h, a h - b h) = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hnn)
    rw [integral_sub ha hb, hm]
    exact sub_nonpos.mpr h
  have hae := (integral_eq_zero_iff_of_nonneg_ae hnn (ha.sub hb)).mp h0
  have hne : ∀ᵐ h : ℝ, h ≠ 0 := by
    rw [ae_iff]
    simp
  have hz : a =ᵐ[volume] 0 := by
    filter_upwards [hae, hne, (dens_int hac).prod_right_ae] with h he hh hi
    have h0' : 0 ≤ a h := integral_nonneg (dens_nonneg μ h)
    by_contra h'
    have hp : 0 < a h := lt_of_le_of_ne h0' (Ne.symm h')
    have hl : b h < a h := lin_strict hac hi (dens_nonneg μ h) hp (by positivity)
    exact (sub_pos.mpr hl).ne' he
  rw [integral_congr_ae hz] at hm
  simp at hm

theorem cap_uniform (hac : μ ≪ volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ v : ℝ, ε ≤ |v| → cap μ v ≤ ρ := by
  have he := (cap_decay hac).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
    Filter.eventually_atTop] at he
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := he
  let U := max ε (max |a| |b|)
  let K := Set.Icc (-U) (-ε) ∪ Set.Icc ε U
  have hk : IsCompact K := isCompact_Icc.union isCompact_Icc
  have hn : K.Nonempty := ⟨ε, Or.inr ⟨le_rfl, le_max_left _ _⟩⟩
  obtain ⟨w, hw, hw'⟩ := hk.exists_isMaxOn hn (cap_cont hac).continuousOn
  have hw0 : w ≠ 0 := by
    rcases hw with hw | hw
    · exact (lt_of_le_of_lt hw.2 (neg_lt_zero.mpr hε)).ne
    · exact (hε.trans_le hw.1).ne'
  refine ⟨max (1 / 2) (cap μ w), le_trans (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (cap_lt hac hw0), fun v hv => ?_⟩
  by_cases hl : v ≤ a
  · exact (ha v hl).le.trans (le_max_left _ _)
  by_cases hr : b ≤ v
  · exact (hb v hr).le.trans (le_max_left _ _)
  refine le_trans (show cap μ v ≤ cap μ w from hw' ?_) (le_max_right _ _)
  have ua : |a| ≤ U := (le_max_left _ _).trans (le_max_right _ _)
  have ub : |b| ≤ U := (le_max_right _ _).trans (le_max_right _ _)
  rcases le_or_gt 0 v with h | h
  · rw [abs_of_nonneg h] at hv
    exact Or.inr ⟨hv, (not_le.mp hr).le.trans ((le_abs_self _).trans ub)⟩
  · rw [abs_of_neg h] at hv
    exact Or.inl ⟨by linarith [neg_abs_le a], by linarith⟩

/-- The change of variables h = x − y on two independent copies. -/
theorem phase_square (hac : μ ≪ volume) (f : ℝ → ℂ) (fm : Measurable f)
    (fu : ∀ y, ‖f y‖ = 1) :
    (↑‖∫ y, f y ∂μ‖ : ℂ) ^ 2 =
      ∫ h, ∫ y, (dens μ h y : ℂ) * (f (h + y) * (starRingEnd ℂ) (f y)) ∂μ := by
  let F := fun h y => (dens μ h y : ℂ) * (f (h + y) * (starRingEnd ℂ) (f y))
  have iF : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (dens_int hac).mono' ?_ (ae_of_all _ fun q => ?_)
    · have hf : Measurable (Function.uncurry F) :=
        (Complex.continuous_ofReal.measurable.comp (dens_meas μ)).mul
          ((fm.comp (measurable_fst.add measurable_snd)).mul
            (Complex.continuous_conj.measurable.comp (fm.comp measurable_snd)))
      exact hf.aestronglyMeasurable
    · simp only [Function.uncurry, F, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (dens_nonneg μ _ _), Complex.norm_conj, fu, one_mul, mul_one, le_refl]
  rw [integral_integral_swap iF, ← Complex.mul_conj', ← integral_conj, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have he := integral_rnDeriv_smul (f := fun x => f x * (starRingEnd ℂ) (f y)) hac
  rw [integral_mul_const] at he
  dsimp only
  rw [← he, ← integral_add_right_eq_self _ y]
  simp only [F, dens, Complex.real_smul]

/-- Uniform in u, even with u varying arbitrarily with v. -/
theorem quad_sq_le (ν : ProbabilityMeasure ℝ) (hac : (ν : Measure ℝ) ≪ volume) (u v : ℝ) :
    ‖quadCF ν 0 u v‖ ^ 2 ≤ cap (ν : Measure ℝ) v := by
  let f : ℝ → ℂ := fun x => Complex.exp ((qPhase u v x : ℝ) * I)
  have hf : Measurable f := by unfold f qPhase; fun_prop
  have hu : ∀ y, ‖f y‖ = 1 := fun y => Complex.norm_exp_ofReal_mul_I _
  have e : quadCF ν 0 u v = ∫ y, f y ∂(ν : Measure ℝ) := by
    simp only [quadCF, f, zero_mul, Real.exp_zero, Complex.ofReal_one, one_mul]
  rw [e]
  have hi := phase_square hac f hf hu
  have eq : ‖∫ y, f y ∂(ν : Measure ℝ)‖ ^ 2 =
      ‖(↑‖∫ y, f y ∂(ν : Measure ℝ)‖ : ℂ) ^ 2‖ := by
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm]
  rw [eq, hi]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  unfold cap
  refine integral_congr_ae (ae_of_all _ fun h => ?_)
  have phase : ∀ y, f (h + y) * (starRingEnd ℂ) (f y) =
      f h * Complex.exp (((2 * h * v) * y : ℝ) * I) := by
    intro y
    unfold f
    rw [← Complex.exp_conj, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, qPhase]
    push_cast
    ring
  have key : (∫ y, (dens (ν : Measure ℝ) h y : ℂ) *
      (f (h + y) * (starRingEnd ℂ) (f y)) ∂(ν : Measure ℝ)) =
      f h * lin (ν : Measure ℝ) (dens (ν : Measure ℝ) h) (2 * h * v) := by
    unfold lin
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [phase, mul_left_comm]
  dsimp only
  rw [key, norm_mul, hu, one_mul]

end WeightGap
end Section811
end OrdinaryWildThreeHalves
