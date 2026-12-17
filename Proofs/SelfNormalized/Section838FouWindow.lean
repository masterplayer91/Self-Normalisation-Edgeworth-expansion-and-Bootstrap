import SelfNormalized.Section837Compare
set_option maxHeartbeats 3200000
-- Unchanged analytic lemmas from Self_Normalized_Bootstrap.lean
section
noncomputable section
open MeasureTheory ProbabilityTheory Set
namespace SelfNormalized.WildFourier
private def wave (v : ℝ) : ℂ := Complex.exp (v * Complex.I)
private lemma wave_norm (v : ℝ) : ‖wave v‖ = 1 := Complex.norm_exp_ofReal_mul_I _
private lemma wave_add (u v : ℝ) : wave (u+v) = wave u * wave v := by
  simp only [wave, Complex.ofReal_add, add_mul, Complex.exp_add]
private lemma wave_char (μ : Measure ℝ) (u : ℝ) :
    (∫ z, wave (u*z) ∂μ) = charFun μ u := by simp [wave, charFun_apply_real]
private lemma wave_gauss (u : ℝ) :
    (∫ z, wave (u*z) ∂(gaussianReal 0 1)) = (Real.exp (-(u^2)/2) : ℝ) := by
  rw [wave_char, charFun_gaussianReal, Complex.ofReal_exp]
  congr 1
  push_cast
  ring
private lemma shifted_char (μ : Measure ℝ) (x t h : ℝ) :
    (∫ z, wave (((z-x)/h)*t) ∂μ) = wave (-(t/h)*x) * charFun μ (t/h) := by
  simp_rw [show ∀ z, (z-x)/h*t = -(t/h)*x+(t/h)*z by intro z; ring, wave_add]
  rw [integral_const_mul, wave_char]
private lemma phase_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (x h : ℝ) :
    Integrable (Function.uncurry (fun (z t : ℝ) => wave (((z-x)/h)*t)))
      (μ.prod (gaussianReal 0 1)) := by
  apply (integrable_const (1:ℝ)).mono' _ (ae_of_all _ fun z => (wave_norm _).le)
  apply Continuous.aestronglyMeasurable
  unfold wave
  fun_prop

/-- Gaussian Fourier smoothing controls a scalar interval probability in terms
of the actual characteristic function at scaled frequencies. -/
theorem interval_gaussian_smoothing (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (x h : ℝ) (hh : 0 < h) :
    μ.real {z | |z-x| ≤ h} ≤ Real.exp (1/2) *
      ∫ t, ‖charFun μ (t/h)‖ ∂(gaussianReal 0 1) := by
  let γ := gaussianReal 0 1
  let kernel := fun z : ℝ => Real.exp (-(((z-x)/h)^2)/2)
  have ki : Integrable kernel μ := by
    refine (integrable_const (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable; unfold kernel; fun_prop) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((z-x)/h)]))
  have hA : MeasurableSet {z : ℝ | |z-x| ≤ h} := measurableSet_le
    (continuous_abs.measurable.comp (measurable_id.sub_const x)) measurable_const
  have mass : μ.real {z | |z-x| ≤ h} ≤ Real.exp (1/2) * ∫ z, kernel z ∂μ := by
    rw [← integral_indicator_one hA, ← integral_const_mul]
    classical
    apply integral_mono ((integrable_const (1:ℝ)).indicator hA) (ki.const_mul _)
    intro z
    by_cases hz : |z-x| ≤ h
    · rw [Set.indicator_of_mem (show z ∈ {v | |v-x| ≤ h} from hz)]
      change 1 ≤ Real.exp (1/2) * Real.exp (-(((z-x)/h)^2)/2)
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hab : |(z-x)/h| ≤ 1 := by rw [abs_div, abs_of_pos hh, div_le_one hh]; exact hz
      have ha := abs_le.mp hab
      change 0 ≤ 1/2 + -(((z-x)/h)^2)/2
      nlinarith [mul_nonneg (sub_nonneg.mpr ha.2) (show 0 ≤ 1+(z-x)/h by linarith [ha.1])]
    · rw [Set.indicator_of_not_mem (show z ∉ {v | |v-x| ≤ h} from hz)]
      exact mul_nonneg (Real.exp_pos (1/2)).le (Real.exp_pos (-(((z-x)/h)^2)/2)).le
  have swap := integral_integral_swap (phase_integrable μ x h)
  have repr : Complex.ofReal (∫ z, kernel z ∂μ : ℝ) =
      ∫ t, wave (-(t/h)*x) * charFun μ (t/h) ∂γ := by
    rw [← integral_complex_ofReal]
    unfold kernel
    simp_rw [← wave_gauss]
    rw [swap]
    simp_rw [shifted_char]
    rfl
  have hn := norm_integral_le_integral_norm
    (μ:=γ) (fun t => wave (-(t/h)*x) * charFun μ (t/h))
  rw [← repr] at hn
  have hp : 0 ≤ ∫ z, kernel z ∂μ := integral_nonneg (fun z => (Real.exp_pos _).le)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp, norm_mul, wave_norm, one_mul] at hn
  exact mass.trans (mul_le_mul_of_nonneg_left hn (Real.exp_pos _).le)


private lemma gaussian_frequency_integral {c h : ℝ} (hc : 0<c) (hh : 0<h) :
    (∫ t, Real.exp (-c*(t/h)^2) ∂(gaussianReal 0 1)) ≤
    (Real.sqrt (2*Real.pi))⁻¹ * (h * Real.sqrt (Real.pi/c)) := by
  let q : ℝ → ℝ := fun t => Real.exp (-c*t^2)
  have hqi : Integrable q := integrable_exp_neg_mul_sq hc
  have hscale : Integrable (fun t : ℝ => q (t/h)) := hqi.comp_div hh.ne'
  have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
    intro t
    unfold gaussianPDFReal
    simp only [NNReal.coe_one, mul_one, sub_zero]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  change (∫ t : ℝ, gaussianPDFReal 0 1 t * q (t/h)) ≤ _
  calc
    _ ≤ ∫ t : ℝ, (Real.sqrt (2*Real.pi))⁻¹ * q (t/h) := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun t => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le
      · exact hscale.const_mul _
      · exact ae_of_all _ fun t => mul_le_mul_of_nonneg_right (hpdf t) (Real.exp_pos _).le
    _ = _ := by
      rw [integral_const_mul, Measure.integral_comp_div, abs_of_pos hh, smul_eq_mul]
      simp only [q, integral_gaussian]

/-- A Gaussian characteristic-function bound up to a damping plateau gives an
exponentially small concentration floor. The constants are explicit. -/
theorem interval_from_fourier_plateau (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {c N : ℝ} (hc : 0<c)
    (damping : ∀ u : ℝ, ‖charFun μ u‖ ≤ Real.exp (-c * min (u^2) N))
    (x h : ℝ) (hh : 0<h) :
    μ.real {z | |z-x| ≤ h} ≤ Real.exp (1/2) *
      ((Real.sqrt (2*Real.pi))⁻¹ * (h * Real.sqrt (Real.pi/c)) + Real.exp (-c*N)) := by
  apply (interval_gaussian_smoothing μ x h hh).trans
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have hi : Integrable (fun t : ℝ => Real.exp (-c*(t/h)^2)) (gaussianReal 0 1) := by
    refine (integrable_const (1:ℝ)).mono' (by apply Continuous.aestronglyMeasurable; fun_prop) ?_
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_one_iff.mpr
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le) (sq_nonneg _)
  calc
    _ ≤ ∫ t, Real.exp (-c*(t/h)^2) + Real.exp (-c*N) ∂(gaussianReal 0 1) := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun _ => norm_nonneg _
      · exact hi.add (integrable_const _)
      · apply ae_of_all
        intro t
        apply (damping (t/h)).trans
        rcases le_total ((t/h)^2) N with ht|ht
        · rw [min_eq_left ht]
          exact le_add_of_nonneg_right (Real.exp_pos _).le
        · rw [min_eq_right ht]
          exact le_add_of_nonneg_left (Real.exp_pos _).le
    _ ≤ _ := by
      rw [integral_add hi (integrable_const _), integral_const]
      simpa using add_le_add_right (gaussian_frequency_integral hc hh) (Real.exp (-c*N))

end SelfNormalized.WildFourier
end
end
section
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace SelfNormalized.AuditRevision

/-- Cauchy--Schwarz on a boundary strip, including zero strip mass. -/
theorem weighted_strip {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (g : X→ℝ) (hg : MemLp g 2 μ) (S : Set X) (hS : MeasurableSet S) :
    (∫ x in S, |g x| ∂μ) ≤ Real.sqrt (∫ x,(g x)^2 ∂μ) * Real.sqrt (μ.real S) := by
  classical
  let f := fun x => |g x|
  let e := S.indicator (fun _ : X => (1:ℝ))
  have hf : MemLp f 2 μ := by simpa [f,Real.norm_eq_abs] using hg.norm
  have he : MemLp e 2 μ := (memLp_const (1:ℝ)).indicator hS
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (f:=f) (g:=e) (ae_of_all _ fun x => abs_nonneg _) (ae_of_all _ fun x => by
      by_cases hx:x∈S <;> simp [e,hx]) (by simpa using hf) (by simpa using he)
  have he2 (x:X) : (e x)^(2:ℝ)=e x := by by_cases hx:x∈S <;> simp [e,hx,Real.zero_rpow]
  have hf2 (x:X) : (f x)^(2:ℝ)=(g x)^2 := by simp [f,Real.rpow_two,sq_abs]
  have heq (x:X) : f x * e x=S.indicator f x := by by_cases hx:x∈S <;> simp [e,hx]
  simp_rw [heq,hf2,he2] at h
  rw [integral_indicator hS,show (∫ x,e x ∂μ)=μ.real S from integral_indicator_one hS,
    ←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at h
  exact h

/-- Signed smoothing in conditional-integral form. Under the product law the
conditional crossing probability outside the strip is at most the noise-tail
mass. The latter is paid linearly, even when the density g changes sign. -/
theorem signed_noise_transfer {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (g : X→ℝ) (hg : MemLp g 2 μ) (A S : Set X) (D : Set Y) (B : Set (X×Y))
    (hA : MeasurableSet A) (hS : MeasurableSet S) (hB : MeasurableSet B)
    (agreement : ∀ x ∉ S, ∀ y ∉ D, (x∈A ↔ (x,y)∈B)) :
    |(∫ x in A,g x ∂μ) - ∫ x,g x*ν.real ((fun y => (x,y)) ⁻¹' B) ∂μ| ≤
      Real.sqrt (∫ x,(g x)^2 ∂μ)*(Real.sqrt (μ.real S)+ν.real D) := by
  classical
  let b := fun x => ν.real ((fun y => (x,y)) ⁻¹' B)
  have hb (x:X) : 0≤b x ∧ b x≤1 := ⟨ENNReal.toReal_nonneg,measureReal_le_one⟩
  have htail : 0≤ν.real D := ENNReal.toReal_nonneg
  have ig := hg.integrable (by norm_num : (1:ENNReal)≤2)
  have hbmeas : Measurable b := (measurable_measure_prodMk_left (ν:=ν) hB).ennreal_toReal
  have ib : Integrable (fun x => g x*b x) μ := by
    apply ig.norm.mono' (hg.aestronglyMeasurable.mul hbmeas.aestronglyMeasurable)
    exact ae_of_all _ fun x => by
      change ‖g x*b x‖ ≤ ‖g x‖
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hb x).1,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (hb x).2
  have localBound (x:X) : |A.indicator g x-g x*b x| ≤ S.indicator (fun z => |g z|) x + (ν.real D)*|g x| := by
    have en (a : ℝ) : |g x*a| = |g x| * |a| := abs_mul ..
    by_cases hx : x∈A
    · rw [Set.indicator_of_mem hx,show g x-g x*b x=g x*(1-b x) by ring,en,
        abs_of_nonneg (sub_nonneg.mpr (hb x).2)]
      by_cases hs : x∈S
      · rw [Set.indicator_of_mem hs]
        nlinarith [mul_nonneg (abs_nonneg (g x)) (hb x).1,mul_nonneg htail (abs_nonneg (g x))]
      · rw [Set.indicator_of_not_mem hs,zero_add]
        have incl : univ ⊆ ((fun y => (x,y)) ⁻¹' B) ∪ D := by
          intro y _; by_cases hd:y∈D
          · exact Or.inr hd
          · exact Or.inl ((agreement x hs y hd).mp hx)
        have m := (measureReal_mono (μ:=ν) incl).trans (measureReal_union_le ..)
        rw [measureReal_univ_eq_one] at m
        change 1 ≤ b x+ν.real D at m
        rw [mul_comm (ν.real D)]
        exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · rw [Set.indicator_of_not_mem hx,zero_sub,abs_neg,en,abs_of_nonneg (hb x).1]
      by_cases hs:x∈S
      · rw [Set.indicator_of_mem hs]
        nlinarith [mul_nonneg (abs_nonneg (g x)) (sub_nonneg.mpr (hb x).2),mul_nonneg htail (abs_nonneg (g x))]
      · rw [Set.indicator_of_not_mem hs,zero_add,mul_comm (ν.real D)]
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        refine measureReal_mono ?_ (measure_ne_top ν D)
        intro y hy
        by_contra hd
        exact hx ((agreement x hs y hd).mpr hy)
  have major : Integrable (fun x => S.indicator (fun z => |g z|) x + ν.real D * |g x|) μ :=
    (ig.abs.indicator hS).add (ig.abs.const_mul _)
  change |(∫ x in A,g x ∂μ) - ∫ x,g x*b x ∂μ| ≤ _
  rw [←integral_indicator hA,←integral_sub (ig.indicator hA) ib,←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le major (ae_of_all _ localBound)).trans
  rw [integral_add (ig.abs.indicator hS) (ig.abs.const_mul _),integral_indicator hS,integral_const_mul]
  have whole := weighted_strip μ g hg univ MeasurableSet.univ
  simp only [Measure.restrict_univ,measureReal_univ_eq_one,Real.sqrt_one,mul_one] at whole
  calc
    _ ≤ Real.sqrt (∫ x,(g x)^2 ∂μ)*Real.sqrt (μ.real S) +
          ν.real D * Real.sqrt (∫ x,(g x)^2 ∂μ) :=
      add_le_add (weighted_strip μ g hg S hS) (mul_le_mul_of_nonneg_left whole htail)
    _ = _ := by ring
end SelfNormalized.AuditRevision
end
end

#print axioms SelfNormalized.WildFourier.interval_from_fourier_plateau
#print axioms SelfNormalized.AuditRevision.signed_noise_transfer
