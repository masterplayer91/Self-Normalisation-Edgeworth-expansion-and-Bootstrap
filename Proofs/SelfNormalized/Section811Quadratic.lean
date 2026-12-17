/-
  §8.11, damping for the lifted (quadratic-phase) multiplier transform, low band.
  `X = aW + bW²`. Under (M) (`ν ≪ volume`) the tilted variance of `X` is positive for
  `(a,b) ≠ 0`, uniformly over `|t| ≤ T` on the unit sup-sphere (compactness), and a third-order
  Taylor bound turns this into `‖E e^{tW} e^{iX}‖ ≤ E e^{tW} · exp(-c(u²+v²))` for small `(u,v)`.
-/
import SelfNormalized.Section811Lift

open MeasureTheory Real Finset Complex

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

def qPhase (a b w : ℝ) : ℝ := a * w + b * w ^ 2

/-- `Z·M₂ - M₁²`, i.e. `Z²·Var_t(aW + bW²)`. -/
def quadGap (ν : ProbabilityMeasure ℝ) (t a b : ℝ) : ℝ :=
  tiltNorm ν t * (∫ w, Real.exp (t * w) * qPhase a b w ^ 2 ∂(ν : Measure ℝ)) -
    (∫ w, Real.exp (t * w) * qPhase a b w ∂(ν : Measure ℝ)) ^ 2

theorem qPhase_bound {a b w B : ℝ} (hw : |w| ≤ B) :
    |qPhase a b w| ≤ |a| * B + |b| * B ^ 2 := by
  unfold qPhase
  calc |a * w + b * w ^ 2| ≤ |a * w| + |b * w ^ 2| := abs_add _ _
    _ = |a| * |w| + |b| * |w| ^ 2 := by rw [abs_mul, abs_mul, abs_pow]
    _ ≤ _ := by gcongr

theorem tilt_bounded_integrable {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (t : ℝ) (g : ℝ → ℝ) (gm : Measurable g) {C : ℝ} (gb : ∀ w, |w| ≤ B → |g w| ≤ C) :
    Integrable (fun w => Real.exp (t * w) * g w) (ν : Measure ℝ) :=
  (integrable_const (Real.exp (|t| * B) * C)).mono'
    ((measurable_const.mul measurable_id).exp.mul gm).aestronglyMeasurable
    ((weight_support weights).mono fun w hw => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      apply mul_le_mul _ (gb w hw) (abs_nonneg _) (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      calc t * w ≤ |t * w| := le_abs_self _
        _ = |t| * |w| := abs_mul _ _
        _ ≤ |t| * B := mul_le_mul_of_nonneg_left hw (abs_nonneg _))

/-- `quadGap = Z · ∫ e^{tw}(X - m)²` with `m = M₁/Z`. -/
theorem quadGap_eq {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) (t a b : ℝ) :
    quadGap ν t a b = tiltNorm ν t * ∫ w, Real.exp (t * w) *
      (qPhase a b w - (∫ y, Real.exp (t * y) * qPhase a b y ∂(ν : Measure ℝ)) / tiltNorm ν t) ^ 2
        ∂(ν : Measure ℝ) := by
  set Z := tiltNorm ν t
  set M1 := ∫ y, Real.exp (t * y) * qPhase a b y ∂(ν : Measure ℝ)
  set M2 := ∫ y, Real.exp (t * y) * qPhase a b y ^ 2 ∂(ν : Measure ℝ)
  have hZ : 0 < Z := tiltNorm_pos ν t weights
  have qm : Measurable (qPhase a b) := by unfold qPhase; fun_prop
  have i0 := exp_tilt_integrable weights t
  have i1 := tilt_bounded_integrable weights t (qPhase a b) qm (C := |a| * B + |b| * B ^ 2)
    (fun w hw => qPhase_bound hw)
  have i2 := tilt_bounded_integrable weights t (fun w => qPhase a b w ^ 2) (qm.pow_const 2)
    (C := (|a| * B + |b| * B ^ 2) ^ 2) (fun w hw => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (qPhase_bound hw) 2)
  have expand : ∀ w, Real.exp (t * w) * (qPhase a b w - M1 / Z) ^ 2 =
      Real.exp (t * w) * qPhase a b w ^ 2 - (2 * (M1 / Z)) * (Real.exp (t * w) * qPhase a b w) +
        (M1 / Z) ^ 2 * Real.exp (t * w) := fun w => by ring
  simp_rw [expand]
  have j2 : Integrable (fun w => Real.exp (t * w) * qPhase a b w ^ 2) (ν : Measure ℝ) := i2
  have j1 : Integrable (fun w => 2 * (M1 / Z) * (Real.exp (t * w) * qPhase a b w)) (ν : Measure ℝ) :=
    i1.const_mul _
  have j0 : Integrable (fun w => (M1 / Z) ^ 2 * Real.exp (t * w)) (ν : Measure ℝ) := i0.const_mul _
  have j21 : Integrable (fun w => Real.exp (t * w) * qPhase a b w ^ 2 -
      2 * (M1 / Z) * (Real.exp (t * w) * qPhase a b w)) (ν : Measure ℝ) := j2.sub j1
  rw [integral_add j21 j0, integral_sub j2 j1, integral_const_mul, integral_const_mul]
  change Z * M2 - M1 ^ 2 = Z * (M2 - 2 * (M1 / Z) * M1 + (M1 / Z) ^ 2 * Z)
  field_simp; ring

/-- **Positivity of the tilted variance of `aW + bW²` under (M).** -/
theorem quadGap_pos (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (t : ℝ) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    0 < quadGap ν t a b := by
  rw [quadGap_eq weights]
  set Z := tiltNorm ν t
  set m := (∫ y, Real.exp (t * y) * qPhase a b y ∂(ν : Measure ℝ)) / Z
  have hZ : 0 < Z := tiltNorm_pos ν t weights
  have qm : Measurable (qPhase a b) := by unfold qPhase; fun_prop
  have iint := tilt_bounded_integrable weights t (fun w => (qPhase a b w - m) ^ 2)
    ((qm.sub_const m).pow_const 2) (C := (|a| * B + |b| * B ^ 2 + |m|) ^ 2) (fun w hw => by
      rw [abs_pow]
      apply pow_le_pow_left₀ (abs_nonneg _)
      exact (abs_sub _ _).trans (by linarith [qPhase_bound (a := a) (b := b) hw]))
  apply mul_pos hZ
  have hnn : 0 ≤ᵐ[(ν : Measure ℝ)] fun w => Real.exp (t * w) * (qPhase a b w - m) ^ 2 :=
    ae_of_all _ fun w => by positivity
  rcases (integral_nonneg_of_ae hnn).lt_or_eq with h | h
  · exact h
  exfalso
  have hz := (integral_eq_zero_iff_of_nonneg_ae hnn iint).mp h.symm
  -- `X = m` almost everywhere
  have hX : ∀ᵐ w ∂(ν : Measure ℝ), w ∈ {w : ℝ | (Polynomial.C b * Polynomial.X ^ 2 +
      Polynomial.C a * Polynomial.X - Polynomial.C m).IsRoot w} := by
    filter_upwards [hz] with w hw
    simp only [Pi.zero_apply, mul_eq_zero, (Real.exp_pos _).ne', false_or, pow_eq_zero_iff,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true] at hw
    simp only [Set.mem_setOf_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    unfold qPhase at hw; linarith
  have hpoly : Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X -
      Polynomial.C m ≠ 0 := by
    intro h0
    have c2 := congrArg (fun P => Polynomial.coeff P 2) h0
    have c1 := congrArg (fun P => Polynomial.coeff P 1) h0
    simp [Polynomial.coeff_X, Polynomial.coeff_C] at c1 c2
    rcases hab with ha | hb
    · exact ha c1
    · exact hb c2
  have hfin := Polynomial.finite_setOf_isRoot hpoly
  have h0 := countable_null hac hfin.countable
  have h1 : (ν : Measure ℝ) {w | (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a *
      Polynomial.X - Polynomial.C m).IsRoot w}ᶜ = 0 := ae_iff.mp hX
  have := measure_univ (μ := (ν : Measure ℝ))
  rw [← Set.union_compl_self {w | (Polynomial.C b * Polynomial.X ^ 2 + Polynomial.C a *
      Polynomial.X - Polynomial.C m).IsRoot w}] at this
  have := (measure_union_le (μ := (ν : Measure ℝ)) _ _).trans_eq (by rw [h0, h1, add_zero]) |>.trans_eq'
    this.symm
  simp at this

theorem quadGap_smul (ν : ProbabilityMeasure ℝ) (t a b l : ℝ) :
    quadGap ν t (l * a) (l * b) = l ^ 2 * quadGap ν t a b := by
  have hq : ∀ w, qPhase (l * a) (l * b) w = l * qPhase a b w := fun w => by unfold qPhase; ring
  unfold quadGap
  simp_rw [hq, mul_pow]
  have e1 : ∀ w, Real.exp (t * w) * (l ^ 2 * qPhase a b w ^ 2) =
      l ^ 2 * (Real.exp (t * w) * qPhase a b w ^ 2) := fun w => by ring
  have e2 : ∀ w, Real.exp (t * w) * (l * qPhase a b w) = l * (Real.exp (t * w) * qPhase a b w) :=
    fun w => by ring
  simp_rw [e1, e2, integral_const_mul]
  ring

theorem tilt_integral_continuousOn (ν : ProbabilityMeasure ℝ) {B T : ℝ} (weights : weightClass ν B)
    (hB : 0 ≤ B) (g : ℝ × ℝ → ℝ → ℝ) (gc : Continuous (Function.uncurry g)) {C : ℝ}
    (gb : ∀ a b w, |a| ≤ 1 → |b| ≤ 1 → |w| ≤ B → |g (a, b) w| ≤ C) :
    ContinuousOn (fun q : ℝ × (ℝ × ℝ) => ∫ w, Real.exp (q.1 * w) * g q.2 w ∂(ν : Measure ℝ))
      (Set.Icc (-T) T ×ˢ (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)) := by
  apply continuousOn_of_dominated (bound := fun _ => Real.exp (T * B) * C)
  · intro q _
    have : Continuous (fun w => Real.exp (q.1 * w) * g q.2 w) := by
      have : Continuous (fun w => g q.2 w) :=
        gc.comp (continuous_const.prodMk continuous_id)
      fun_prop
    exact this.aestronglyMeasurable
  · intro q hq
    obtain ⟨ht, hab⟩ := Set.mem_prod.mp hq
    obtain ⟨ha, hb⟩ := Set.mem_prod.mp hab
    have ht' : |q.1| ≤ T := abs_le.mpr ht
    refine (weight_support weights).mono fun w hw => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    apply mul_le_mul _ (gb q.2.1 q.2.2 w (abs_le.mpr ha) (abs_le.mpr hb) hw) (abs_nonneg _)
      (Real.exp_pos _).le
    apply Real.exp_le_exp.mpr
    calc q.1 * w ≤ |q.1 * w| := le_abs_self _
      _ = |q.1| * |w| := abs_mul _ _
      _ ≤ T * B := mul_le_mul ht' hw (abs_nonneg _) ((abs_nonneg _).trans ht')
  · exact integrable_const _
  · refine ae_of_all _ fun w => Continuous.continuousOn ?_
    have : Continuous (fun q : ℝ × (ℝ × ℝ) => g q.2 w) :=
      gc.comp (continuous_snd.prodMk continuous_const)
    fun_prop

/-- **Uniform positive variance of the lift** over bounded tilts. -/
theorem quadGap_uniform (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T : ℝ} (hT : 0 ≤ T) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ t, |t| ≤ T → ∀ u v : ℝ, κ * (u ^ 2 + v ^ 2) ≤ quadGap ν t u v := by
  set S := Set.Icc (-T) T ×ˢ (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1)
  set K := Set.Icc (-T) T ×ˢ Metric.sphere (0 : ℝ × ℝ) 1
  have hKS : K ⊆ S := by
    rintro ⟨t, a, b⟩ ⟨ht, hab⟩
    refine ⟨ht, ?_, ?_⟩ <;> simp only [mem_sphere_iff_norm, sub_zero, Prod.norm_def,
      Real.norm_eq_abs] at hab
    · exact abs_le.mp (hab ▸ le_max_left _ _)
    · exact abs_le.mp (hab ▸ le_max_right _ _)
  have hcomp : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hne : K.Nonempty := ⟨(0, (1, 0)), ⟨⟨show -T ≤ (0:ℝ) by linarith, hT⟩, by simp [Prod.norm_def]⟩⟩
  have qc : Continuous (Function.uncurry fun (p : ℝ × ℝ) (w : ℝ) => qPhase p.1 p.2 w) := by
    unfold qPhase Function.uncurry; fun_prop
  have qc2 : Continuous (Function.uncurry fun (p : ℝ × ℝ) (w : ℝ) => qPhase p.1 p.2 w ^ 2) := by
    unfold qPhase Function.uncurry; fun_prop
  have bnd : ∀ a b w : ℝ, |a| ≤ 1 → |b| ≤ 1 → |w| ≤ B → |qPhase a b w| ≤ B + B ^ 2 := by
    intro a b w ha hb hw
    refine (qPhase_bound hw).trans ?_
    have : |a| * B ≤ B := mul_le_of_le_one_left hB.le ha
    have : |b| * B ^ 2 ≤ B ^ 2 := mul_le_of_le_one_left (sq_nonneg _) hb
    linarith
  have c1 := tilt_integral_continuousOn ν weights hB.le (T := T) _ qc (C := B + B ^ 2)
    (fun a b w ha hb hw => bnd a b w ha hb hw)
  have c2 := tilt_integral_continuousOn ν weights hB.le (T := T) _ qc2 (C := (B + B ^ 2) ^ 2)
    (fun a b w ha hb hw => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (bnd a b w ha hb hw) 2)
  have c0 : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => tiltNorm ν q.1) S :=
    (tiltNorm_continuous ν weights hB.le (T := T)).comp continuous_fst.continuousOn
      (fun q hq => (Set.mem_prod.mp hq).1)
  have cF : ContinuousOn (fun q : ℝ × (ℝ × ℝ) => quadGap ν q.1 q.2.1 q.2.2) S := by
    unfold quadGap
    exact (c0.mul c2).sub (c1.pow 2)
  obtain ⟨q₀, hq₀, hmin⟩ := hcomp.exists_isMinOn hne (cF.mono hKS)
  have hq₀2 : q₀.2.1 ≠ 0 ∨ q₀.2.2 ≠ 0 := by
    by_contra hc; push_neg at hc
    have := (Set.mem_prod.mp hq₀).2
    simp only [mem_sphere_iff_norm, sub_zero, Prod.norm_def, hc.1, hc.2, norm_zero, max_self] at this
    norm_num at this
  have κ0 := quadGap_pos ν weights hac q₀.1 hq₀2
  refine ⟨quadGap ν q₀.1 q₀.2.1 q₀.2.2 / 2, by positivity, fun t ht u v => ?_⟩
  by_cases h0 : u = 0 ∧ v = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have := quadGap_smul ν t 0 0 0
    simp only [mul_zero, zero_pow two_ne_zero, zero_mul] at this
    rw [this]; simp
  set l := ‖((u, v) : ℝ × ℝ)‖
  have hl : 0 < l := norm_pos_iff.mpr (by
    intro h; apply h0; exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩)
  have hul : |u| ≤ l := by simp only [l, Prod.norm_def, Real.norm_eq_abs]; exact le_max_left _ _
  have hvl : |v| ≤ l := by simp only [l, Prod.norm_def, Real.norm_eq_abs]; exact le_max_right _ _
  have hmem : (t, (u / l, v / l)) ∈ K := by
    refine ⟨abs_le.mp ht, ?_⟩
    simp only [mem_sphere_iff_norm, sub_zero]
    have : ((u / l, v / l) : ℝ × ℝ) = l⁻¹ • ((u, v) : ℝ × ℝ) := by
      ext <;> simp [div_eq_inv_mul]
    rw [this, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl.ne']
  have hm := hmin hmem
  simp only at hm
  have hs := quadGap_smul ν t (u / l) (v / l) l
  rw [mul_div_cancel₀ _ hl.ne', mul_div_cancel₀ _ hl.ne'] at hs
  rw [hs]
  have huv : u ^ 2 + v ^ 2 ≤ 2 * l ^ 2 := by
    have h1 : u ^ 2 ≤ l ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hul 2
    have h2 : v ^ 2 ≤ l ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hvl 2
    linarith
  have hκ : 0 ≤ quadGap ν q₀.1 q₀.2.1 q₀.2.2 := κ0.le
  calc quadGap ν q₀.1 q₀.2.1 q₀.2.2 / 2 * (u ^ 2 + v ^ 2)
      ≤ quadGap ν q₀.1 q₀.2.1 q₀.2.2 / 2 * (2 * l ^ 2) :=
        mul_le_mul_of_nonneg_left huv (by positivity)
    _ = l ^ 2 * quadGap ν q₀.1 q₀.2.1 q₀.2.2 := by ring
    _ ≤ l ^ 2 * quadGap ν t (u / l) (v / l) := mul_le_mul_of_nonneg_left hm (sq_nonneg _)

/-- The lifted one-row transform `E[e^{tW} e^{i(uW + vW²)}]` (unnormalized). -/
def quadCF (ν : ProbabilityMeasure ℝ) (t u v : ℝ) : ℂ :=
  ∫ w, (Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I) ∂(ν : Measure ℝ)

theorem cexp_I_taylor2 {X : ℝ} (hX : |X| ≤ 1) :
    ‖Complex.exp ((X : ℂ) * I) - ((1 - X ^ 2 / 2 : ℝ) + (X : ℂ) * I)‖ ≤ 2 / 9 * |X| ^ 3 := by
  have hx : ‖(X : ℂ) * I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; exact hX
  have h := Complex.exp_bound hx (n := 3) (by norm_num)
  have hs : ∑ m ∈ Finset.range 3, ((X : ℂ) * I) ^ m / (m.factorial : ℂ) =
      ((1 - X ^ 2 / 2 : ℝ) : ℂ) + (X : ℂ) * I := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero, pow_one,
      Nat.cast_one, div_one, zero_add, mul_pow, Complex.I_sq]
    push_cast; ring
  rw [hs] at h
  rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs] at h
  convert h using 1; simp [Nat.factorial]; norm_num; ring

/-- Decomposition `quadCF = (Z - M₂/2) + i M₁ + remainder`. -/
theorem quadCF_decomp (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B) (t u v : ℝ) :
    quadCF ν t u v - (((tiltNorm ν t - (∫ w, Real.exp (t * w) * qPhase u v w ^ 2 ∂(ν : Measure ℝ)) / 2
        : ℝ) : ℂ) + ((∫ w, Real.exp (t * w) * qPhase u v w ∂(ν : Measure ℝ) : ℝ) : ℂ) * I) =
      ∫ w, (Real.exp (t * w) : ℂ) * (Complex.exp ((qPhase u v w : ℂ) * I) -
        (((1 - qPhase u v w ^ 2 / 2 : ℝ) : ℂ) + (qPhase u v w : ℂ) * I)) ∂(ν : Measure ℝ) := by
  have qm : Measurable (qPhase u v) := by unfold qPhase; fun_prop
  have i0 := exp_tilt_integrable weights t
  have i1 := tilt_bounded_integrable weights t (qPhase u v) qm (C := |u| * B + |v| * B ^ 2)
    (fun w hw => qPhase_bound hw)
  have i2 := tilt_bounded_integrable weights t (fun w => qPhase u v w ^ 2) (qm.pow_const 2)
    (C := (|u| * B + |v| * B ^ 2) ^ 2) (fun w hw => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (qPhase_bound hw) 2)
  have iC : Integrable (fun w => (Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I))
      (ν : Measure ℝ) := by
    have i0c : Integrable (fun w => ((Real.exp (t * w) : ℝ) : ℂ)) (ν : Measure ℝ) := i0.ofReal
    refine i0c.norm.mono' ?_ (ae_of_all _ fun w => ?_)
    · exact (Continuous.aestronglyMeasurable (by unfold qPhase; fun_prop))
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  have iR : Integrable (fun w => ((Real.exp (t * w) - Real.exp (t * w) * qPhase u v w ^ 2 / 2 : ℝ) : ℂ))
      (ν : Measure ℝ) := (i0.sub (i2.div_const 2)).ofReal
  have iI : Integrable (fun w => ((Real.exp (t * w) * qPhase u v w : ℝ) : ℂ) * I) (ν : Measure ℝ) :=
    i1.ofReal.mul_const I
  have split : ∀ w, (Real.exp (t * w) : ℂ) * (Complex.exp ((qPhase u v w : ℂ) * I) -
      (((1 - qPhase u v w ^ 2 / 2 : ℝ) : ℂ) + (qPhase u v w : ℂ) * I)) =
      (Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I) -
        (((Real.exp (t * w) - Real.exp (t * w) * qPhase u v w ^ 2 / 2 : ℝ) : ℂ) +
          ((Real.exp (t * w) * qPhase u v w : ℝ) : ℂ) * I) := fun w => by push_cast; ring
  simp_rw [split]
  have iRI : Integrable (fun w => ((Real.exp (t * w) - Real.exp (t * w) * qPhase u v w ^ 2 / 2 : ℝ) : ℂ) +
      ((Real.exp (t * w) * qPhase u v w : ℝ) : ℂ) * I) (ν : Measure ℝ) := iR.add iI
  have i2' : Integrable (fun w => Real.exp (t * w) * qPhase u v w ^ 2 / 2) (ν : Measure ℝ) :=
    i2.div_const 2
  rw [integral_sub iC iRI, integral_add iR iI, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, integral_sub i0 i2', integral_div]
  rfl

theorem tiltNorm_le_exp {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B) {T t : ℝ}
    (ht : |t| ≤ T) : tiltNorm ν t ≤ Real.exp (T * B) := by
  unfold tiltNorm
  calc ∫ w, Real.exp (t * w) ∂(ν : Measure ℝ) ≤ ∫ _w, Real.exp (T * B) ∂(ν : Measure ℝ) :=
        integral_mono_ae (exp_tilt_integrable weights t) (integrable_const _)
          ((weight_support weights).mono fun w hw => Real.exp_le_exp.mpr (by
            calc t * w ≤ |t * w| := le_abs_self _
              _ = |t| * |w| := abs_mul _ _
              _ ≤ T * B := mul_le_mul ht hw (abs_nonneg _) ((abs_nonneg _).trans ht)))
    _ = _ := by simp

/-- The real algebra closing the low-band bound. -/
theorem damping_algebra {Z Zhi κ S gap M2 N R Nq ε Bq K2 D0 : ℝ}
    (hZ : 0 < Z) (hZhi : Z ≤ Zhi) (hκD : 4 * D0 * Zhi ^ 2 ≤ κ) (hD0 : 0 ≤ D0) (hS : 0 ≤ S)
    (hK2S : K2 * S ≤ 1) (hK2D : K2 ^ 2 * S ≤ 4 * D0) (hRD : 2 / 9 * (ε * Bq) * K2 ≤ D0 / 2)
    (hNq : Nq ≤ N + R) (hN0 : 0 ≤ N) (hN2 : N ^ 2 = Z ^ 2 - gap + M2 ^ 2 / 4)
    (hR : R ≤ Z * (2 / 9 * (ε * Bq) * (K2 * S)))
    (hM20 : 0 ≤ M2) (hM2 : M2 ≤ Z * (K2 * S)) (hgap1 : κ * S ≤ gap) (hgap2 : gap ≤ Z * M2) :
    Nq ≤ Z * Real.exp (-(D0 * S)) := by
  have hZ2 : Z ^ 2 ≤ Zhi ^ 2 := pow_le_pow_left₀ hZ.le hZhi 2
  have k1 : 4 * D0 * Z ^ 2 * S ≤ κ * S := by
    apply mul_le_mul_of_nonneg_right _ hS
    nlinarith [mul_le_mul_of_nonneg_left hZ2 (by linarith : (0:ℝ) ≤ 4 * D0)]
  have m2sq : M2 ^ 2 ≤ Z ^ 2 * (K2 * S) ^ 2 := by
    have := pow_le_pow_left₀ hM20 hM2 2; rw [mul_pow] at this; exact this
  have q1 : Z ^ 2 * (K2 * S) ^ 2 / 4 ≤ D0 * Z ^ 2 * S := by
    have : (K2 * S) ^ 2 = (K2 ^ 2 * S) * S := by ring
    rw [this]
    have h := mul_le_mul_of_nonneg_right hK2D hS
    have hz := sq_nonneg Z
    nlinarith [mul_le_mul_of_nonneg_left h hz]
  have hN2' : N ^ 2 ≤ Z ^ 2 * (1 - 3 * D0 * S) := by
    rw [hN2]; nlinarith
  have small : 3 * D0 * S / 2 ≤ 1 := by
    have chain : Z ^ 2 * (4 * D0 * S) ≤ Z ^ 2 * (K2 * S) := by
      have e1 : Z * M2 ≤ Z * (Z * (K2 * S)) := mul_le_mul_of_nonneg_left hM2 hZ.le
      have e2 : Z ^ 2 * (4 * D0 * S) = 4 * D0 * Z ^ 2 * S := by ring
      have e3 : Z * (Z * (K2 * S)) = Z ^ 2 * (K2 * S) := by ring
      linarith
    have h0 : 4 * D0 * S ≤ K2 * S := le_of_mul_le_mul_left chain (by positivity)
    linarith
  have hN : N ≤ Z * (1 - 3 * D0 * S / 2) := by
    have hsq : N ^ 2 ≤ (Z * (1 - 3 * D0 * S / 2)) ^ 2 := by
      have : Z ^ 2 * (1 - 3 * D0 * S) ≤ (Z * (1 - 3 * D0 * S / 2)) ^ 2 := by
        nlinarith [sq_nonneg (Z * (3 * D0 * S / 2))]
      linarith
    have hpos : 0 ≤ Z * (1 - 3 * D0 * S / 2) := mul_nonneg hZ.le (by linarith)
    exact (pow_le_pow_iff_left₀ hN0 hpos (by norm_num)).mp hsq
  have hR' : R ≤ Z * (D0 * S / 2) := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ hZ.le)
    have := mul_le_mul_of_nonneg_right hRD hS
    nlinarith
  calc Nq ≤ N + R := hNq
    _ ≤ Z * (1 - 3 * D0 * S / 2) + Z * (D0 * S / 2) := add_le_add hN hR'
    _ = Z * (1 - D0 * S) := by ring
    _ ≤ Z * Real.exp (-(D0 * S)) :=
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(D0 * S))]) hZ.le

set_option maxHeartbeats 1000000 in
/-- **Low-band damping of the lifted transform under (M).** -/
theorem quad_low_band (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T : ℝ} (hT : 0 ≤ T) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ t, |t| ≤ T → ∀ u v : ℝ, |u| ≤ ε → |v| ≤ ε →
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * (u ^ 2 + v ^ 2))) := by
  obtain ⟨κ, hκ, hgap⟩ := quadGap_uniform ν weights hac hB hT
  set Zhi := Real.exp (T * B)
  set Bq := B + B ^ 2
  set K2 := 2 * Bq ^ 2
  set D0 := κ / (4 * Zhi ^ 2)
  set E := K2 ^ 2 / 2 + Bq * K2 + 2 * K2 + Bq + 1
  have hBq : 0 < Bq := by positivity
  have hK2 : 0 < K2 := by positivity
  have hD0 : 0 < D0 := by positivity
  have hE : 0 < E := by positivity
  set ε := min 1 (min D0 1 / E)
  have hε : 0 < ε := lt_min one_pos (div_pos (lt_min hD0 one_pos) hE)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεE : ε * E ≤ min D0 1 := by
    have := min_le_right 1 (min D0 1 / E)
    calc ε * E ≤ (min D0 1 / E) * E := mul_le_mul_of_nonneg_right this hE.le
      _ = min D0 1 := div_mul_cancel₀ _ hE.ne'
  have hεD : ε * E ≤ D0 := hεE.trans (min_le_left _ _)
  have hε1' : ε * E ≤ 1 := hεE.trans (min_le_right _ _)
  refine ⟨ε, D0, hε, hD0, fun t ht u v hu hv => ?_⟩
  set S := u ^ 2 + v ^ 2
  set Z := tiltNorm ν t
  set M1 := ∫ w, Real.exp (t * w) * qPhase u v w ∂(ν : Measure ℝ)
  set M2 := ∫ w, Real.exp (t * w) * qPhase u v w ^ 2 ∂(ν : Measure ℝ)
  have hZ : 0 < Z := tiltNorm_pos ν t weights
  have hZhi : Z ≤ Zhi := tiltNorm_le_exp weights ht
  have hS : 0 ≤ S := by positivity
  have hS2 : S ≤ 2 * ε ^ 2 := by
    have h1 : u ^ 2 ≤ ε ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hu 2
    have h2 : v ^ 2 ≤ ε ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hv 2
    show u ^ 2 + v ^ 2 ≤ 2 * ε ^ 2
    linarith
  -- pointwise bounds on the support
  have hX1 : ∀ w, |w| ≤ B → |qPhase u v w| ≤ ε * Bq := fun w hw => by
    refine (qPhase_bound hw).trans ?_
    have := mul_le_mul_of_nonneg_right hu hB.le
    have := mul_le_mul_of_nonneg_right hv (sq_nonneg B)
    simp only [Bq]; nlinarith
  have hXle1 : ε * Bq ≤ 1 := by
    have : Bq ≤ E := by simp only [E]; nlinarith [sq_nonneg K2, mul_pos hBq hK2]
    calc ε * Bq ≤ ε * E := mul_le_mul_of_nonneg_left this hε.le
      _ ≤ 1 := hε1'
  have hX2 : ∀ w, |w| ≤ B → qPhase u v w ^ 2 ≤ K2 * S := fun w hw => by
    have hq := qPhase_bound (a := u) (b := v) hw
    have hB2 : B ^ 2 ≤ Bq ^ 2 := pow_le_pow_left₀ hB.le (by simp only [Bq]; nlinarith) 2
    have hB4 : (B ^ 2) ^ 2 ≤ Bq ^ 2 := pow_le_pow_left₀ (sq_nonneg _) (by simp only [Bq]; nlinarith) 2
    calc qPhase u v w ^ 2 = |qPhase u v w| ^ 2 := (sq_abs _).symm
      _ ≤ (|u| * B + |v| * B ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hq 2
      _ ≤ 2 * (u ^ 2 * B ^ 2) + 2 * (v ^ 2 * (B ^ 2) ^ 2) := by
          nlinarith [sq_nonneg (|u| * B - |v| * B ^ 2), sq_abs u, sq_abs v]
      _ ≤ 2 * (u ^ 2 * Bq ^ 2) + 2 * (v ^ 2 * Bq ^ 2) := by gcongr
      _ = K2 * S := by simp only [K2, S]; ring
  -- M2 ≤ Z K2 S
  have qm : Measurable (qPhase u v) := by unfold qPhase; fun_prop
  have i0 := exp_tilt_integrable weights t
  have i2 := tilt_bounded_integrable weights t (fun w => qPhase u v w ^ 2) (qm.pow_const 2)
    (C := (|u| * B + |v| * B ^ 2) ^ 2) (fun w hw => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (qPhase_bound hw) 2)
  have hM2 : M2 ≤ Z * (K2 * S) := by
    calc M2 ≤ ∫ w, Real.exp (t * w) * (K2 * S) ∂(ν : Measure ℝ) :=
          integral_mono_ae i2 (i0.mul_const _) ((weight_support weights).mono fun w hw =>
            mul_le_mul_of_nonneg_left (hX2 w hw) (Real.exp_pos _).le)
      _ = Z * (K2 * S) := by rw [integral_mul_const]; rfl
  have hM20 : 0 ≤ M2 := integral_nonneg fun w => by positivity
  -- remainder
  set Rm := ∫ w, (Real.exp (t * w) : ℂ) * (Complex.exp ((qPhase u v w : ℂ) * I) -
        (((1 - qPhase u v w ^ 2 / 2 : ℝ) : ℂ) + (qPhase u v w : ℂ) * I)) ∂(ν : Measure ℝ)
  have hR : ‖Rm‖ ≤ Z * (2 / 9 * (ε * Bq) * (K2 * S)) := by
    have := norm_integral_le_of_norm_le (i0.mul_const (2 / 9 * (ε * Bq) * (K2 * S)))
      ((weight_support weights).mono fun w hw => by
        show ‖(Real.exp (t * w) : ℂ) * (Complex.exp ((qPhase u v w : ℂ) * I) -
          (((1 - qPhase u v w ^ 2 / 2 : ℝ) : ℂ) + (qPhase u v w : ℂ) * I))‖ ≤
            Real.exp (t * w) * (2 / 9 * (ε * Bq) * (K2 * S))
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        refine (cexp_I_taylor2 ((hX1 w hw).trans hXle1)).trans ?_
        have a1 := hX1 w hw
        have a2 := hX2 w hw
        have : |qPhase u v w| ^ 3 = |qPhase u v w| * qPhase u v w ^ 2 := by
          rw [pow_succ', sq_abs]
        rw [this]
        have : |qPhase u v w| * qPhase u v w ^ 2 ≤ (ε * Bq) * (K2 * S) :=
          mul_le_mul a1 a2 (sq_nonneg _) (by positivity)
        have h9 := mul_le_mul_of_nonneg_left this (by norm_num : (0:ℝ) ≤ 2 / 9)
        calc 2 / 9 * (|qPhase u v w| * qPhase u v w ^ 2) ≤ 2 / 9 * ((ε * Bq) * (K2 * S)) := h9
          _ = 2 / 9 * (ε * Bq) * (K2 * S) := by ring)
    rw [integral_mul_const] at this; exact this
  -- main term and the algebra
  have hmain_sq : ‖(((Z - M2 / 2 : ℝ) : ℂ) + (M1 : ℂ) * I)‖ ^ 2 =
      Z ^ 2 - quadGap ν t u v + M2 ^ 2 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_add_mul_I]
    simp only [quadGap, Z, M1, M2]; ring
  have hdec := quadCF_decomp ν weights t u v
  have hNq : ‖quadCF ν t u v‖ ≤ ‖(((Z - M2 / 2 : ℝ) : ℂ) + (M1 : ℂ) * I)‖ + ‖Rm‖ := by
    have h2 : quadCF ν t u v - (((Z - M2 / 2 : ℝ) : ℂ) + (M1 : ℂ) * I) = Rm := hdec
    have : quadCF ν t u v = (((Z - M2 / 2 : ℝ) : ℂ) + (M1 : ℂ) * I) + Rm := by
      linear_combination h2
    rw [this]; exact norm_add_le _ _
  have hgap2 : quadGap ν t u v ≤ Z * M2 := by
    simp only [quadGap]; nlinarith [sq_nonneg M1]
  have hSdef : S = u ^ 2 + v ^ 2 := rfl
  have hK2S : K2 * S ≤ 1 := by
    have h2 : 2 * K2 ≤ E := by simp only [E]; nlinarith [sq_nonneg K2, mul_pos hBq hK2]
    have h3 : ε * (2 * K2) ≤ 1 := (mul_le_mul_of_nonneg_left h2 hε.le).trans hε1'
    have h5 : ε ^ 2 ≤ ε := by nlinarith
    have h4 : S ≤ 2 * ε := by linarith
    have h6 := mul_le_mul_of_nonneg_left h4 hK2.le
    linarith
  have hK2D : K2 ^ 2 * S ≤ 4 * D0 := by
    have h2 : K2 ^ 2 / 2 ≤ E := by simp only [E]; nlinarith [mul_pos hBq hK2]
    have h3 : ε * (K2 ^ 2 / 2) ≤ D0 := (mul_le_mul_of_nonneg_left h2 hε.le).trans hεD
    have h5 : ε ^ 2 ≤ ε := by nlinarith
    have h4 : S ≤ 2 * ε := by linarith
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg K2)
    have e : K2 ^ 2 * (2 * ε) = 4 * (ε * (K2 ^ 2 / 2)) := by ring
    linarith
  have hRD : 2 / 9 * (ε * Bq) * K2 ≤ D0 / 2 := by
    have h2 : Bq * K2 ≤ E := by simp only [E]; nlinarith [sq_nonneg K2, hK2, hBq]
    have h3 : ε * (Bq * K2) ≤ D0 := (mul_le_mul_of_nonneg_left h2 hε.le).trans hεD
    have hm : 0 ≤ ε * (Bq * K2) := by positivity
    have e : 2 / 9 * (ε * Bq) * K2 = 2 / 9 * (ε * (Bq * K2)) := by ring
    rw [e]
    have h7 : 2 / 9 * (ε * (Bq * K2)) ≤ 1 / 2 * (ε * (Bq * K2)) :=
      mul_le_mul_of_nonneg_right (by norm_num) hm
    have h8 : 1 / 2 * (ε * (Bq * K2)) ≤ 1 / 2 * D0 := mul_le_mul_of_nonneg_left h3 (by norm_num)
    have h9 : 1 / 2 * D0 = D0 / 2 := by ring
    exact h7.trans (h8.trans h9.le)
  have hκD : 4 * D0 * Zhi ^ 2 ≤ κ := by
    have h : D0 * (4 * Zhi ^ 2) = κ := div_mul_cancel₀ _ (by positivity)
    have e : 4 * D0 * Zhi ^ 2 = D0 * (4 * Zhi ^ 2) := by ring
    linarith
  exact damping_algebra hZ hZhi hκD hD0.le hS hK2S hK2D hRD hNq (norm_nonneg _) hmain_sq hR
    hM20 hM2 (hgap t ht u v) hgap2

/-- Perturbation: a small quadratic coefficient moves the transform by at most `2|v|B² Z`. -/
theorem quadCF_sub_tiltedCF {ν : ProbabilityMeasure ℝ} {B : ℝ} (weights : weightClass ν B)
    (t u v : ℝ) (hv : |v| * B ^ 2 ≤ 1) :
    ‖quadCF ν t u v - tiltedCF ν t u‖ ≤ 2 * (|v| * B ^ 2) * tiltNorm ν t := by
  have i0 := exp_tilt_integrable weights t
  have iq : Integrable (fun w => (Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I))
      (ν : Measure ℝ) := by
    have i0c : Integrable (fun w => ((Real.exp (t * w) : ℝ) : ℂ)) (ν : Measure ℝ) := i0.ofReal
    refine i0c.norm.mono' (Continuous.aestronglyMeasurable (by unfold qPhase; fun_prop))
      (ae_of_all _ fun w => ?_)
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  unfold quadCF
  rw [tiltedCF, ← integral_sub iq (tiltedCF_integrable weights t u)]
  have := norm_integral_le_of_norm_le (i0.mul_const (2 * (|v| * B ^ 2)))
    ((weight_support weights).mono fun w hw => by
      show ‖(Real.exp (t * w) : ℂ) * Complex.exp ((qPhase u v w : ℂ) * I) -
        (Real.exp (t * w) : ℂ) * Complex.exp (((u * w : ℝ) : ℂ) * I)‖ ≤
          Real.exp (t * w) * (2 * (|v| * B ^ 2))
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
      have e : Complex.exp ((qPhase u v w : ℂ) * I) - Complex.exp (((u * w : ℝ) : ℂ) * I) =
          Complex.exp (((u * w : ℝ) : ℂ) * I) * (Complex.exp (((v * w ^ 2 : ℝ) : ℂ) * I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]; unfold qPhase; push_cast; ring_nf
      rw [e, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hx : ‖((v * w ^ 2 : ℝ) : ℂ) * I‖ = |v| * w ^ 2 := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (sq_nonneg w)]
      have hw2 : w ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hw 2
      have hle : |v| * w ^ 2 ≤ |v| * B ^ 2 := mul_le_mul_of_nonneg_left hw2 (abs_nonneg _)
      have h := Complex.norm_exp_sub_one_le (x := ((v * w ^ 2 : ℝ) : ℂ) * I) (by rw [hx]; linarith)
      rw [hx] at h
      linarith)
  rw [integral_mul_const] at this
  calc _ ≤ _ := this
    _ = 2 * (|v| * B ^ 2) * tiltNorm ν t := by rw [mul_comm]; rfl

/-- **All-band damping of the lifted row transform** for a small quadratic coefficient. -/
theorem quad_row_damping (ν : ProbabilityMeasure ℝ) {B : ℝ} (weights : weightClass ν B)
    (hac : (ν : Measure ℝ) ≪ volume) (hB : 0 < B) {T : ℝ} (hT : 0 ≤ T) :
    ∃ c v₀ u₁ : ℝ, 0 < c ∧ 0 < v₀ ∧ 0 < u₁ ∧ ∀ t, |t| ≤ T → ∀ u v : ℝ, |v| ≤ v₀ →
      ‖quadCF ν t u v‖ ≤ tiltNorm ν t * Real.exp (-(c * min (u ^ 2) (u₁ ^ 2))) := by
  obtain ⟨ε, c₀, hε, hc₀, hlow⟩ := quad_low_band ν weights hac hB hT
  obtain ⟨δ, hδ, hδ2, hdef⟩ := tiltedCF_deficit ν weights hac hB hT hε
  set v₀ := min ε (min (δ / (4 * B ^ 2)) (1 / B ^ 2))
  have hv₀ : 0 < v₀ := lt_min hε (lt_min (by positivity) (by positivity))
  refine ⟨min c₀ (δ / (2 * ε ^ 2)), v₀, ε, lt_min hc₀ (by positivity), hv₀, hε,
    fun t ht u v hv => ?_⟩
  have hZ : 0 < tiltNorm ν t := tiltNorm_pos ν t weights
  set c := min c₀ (δ / (2 * ε ^ 2))
  rcases le_or_lt |u| ε with hu | hu
  · have h := hlow t ht u v hu (hv.trans (min_le_left _ _))
    refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hZ.le)
    have : c * min (u ^ 2) (ε ^ 2) ≤ c₀ * (u ^ 2 + v ^ 2) := by
      have h1 : c ≤ c₀ := min_le_left _ _
      have h2 : min (u ^ 2) (ε ^ 2) ≤ u ^ 2 + v ^ 2 := (min_le_left _ _).trans
        (by nlinarith [sq_nonneg v])
      have hc : 0 ≤ c := (lt_min hc₀ (by positivity)).le
      exact mul_le_mul h1 h2 (le_min (sq_nonneg _) (sq_nonneg _)) hc₀.le
    linarith
  · have hvB : |v| * B ^ 2 ≤ δ / 4 := by
      have : |v| ≤ δ / (4 * B ^ 2) := hv.trans ((min_le_right _ _).trans (min_le_left _ _))
      calc |v| * B ^ 2 ≤ δ / (4 * B ^ 2) * B ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = δ / 4 := by field_simp; ring
    have hv1 : |v| * B ^ 2 ≤ 1 := by linarith
    have hp := quadCF_sub_tiltedCF weights t u v hv1
    have hd := hdef t ht u hu.le
    have hq : ‖quadCF ν t u v‖ ≤ (1 - δ / 2) * tiltNorm ν t := by
      calc ‖quadCF ν t u v‖ ≤ ‖tiltedCF ν t u‖ + ‖quadCF ν t u v - tiltedCF ν t u‖ := by
            have := norm_add_le (tiltedCF ν t u) (quadCF ν t u v - tiltedCF ν t u)
            simpa using this
        _ ≤ (1 - δ) * tiltNorm ν t + 2 * (δ / 4) * tiltNorm ν t := by
            apply add_le_add hd
            exact hp.trans (mul_le_mul_of_nonneg_right (by linarith) hZ.le)
        _ = (1 - δ / 2) * tiltNorm ν t := by ring
    refine hq.trans ?_
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hZ.le
    have hmin : min (u ^ 2) (ε ^ 2) = ε ^ 2 := min_eq_right (by
      rw [← sq_abs u]; exact pow_le_pow_left₀ hε.le hu.le 2)
    rw [hmin]
    have : c * ε ^ 2 ≤ δ / 2 := by
      have h1 : c ≤ δ / (2 * ε ^ 2) := min_le_right _ _
      calc c * ε ^ 2 ≤ δ / (2 * ε ^ 2) * ε ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        _ = δ / 2 := by field_simp; ring
    linarith [Real.add_one_le_exp (-(c * ε ^ 2)), Real.exp_le_exp.mpr (neg_le_neg this)]

end Section811
end OrdinaryWildThreeHalves
