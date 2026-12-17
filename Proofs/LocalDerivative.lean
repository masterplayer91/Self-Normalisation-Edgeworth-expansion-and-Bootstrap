import Self_Normalized_Bootstrap

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.GrowingGaussian

/-- Every permutation chooses a unique ordered list of scatter directions,
even when some entries of the original list coincide. -/
theorem scatter_label_sum {b p : ℕ} (γ : Fin b → Fin p) :
    (∑ β : Fin b → Fin p, ∑ σ : Equiv.Perm (Fin b),
      if β = γ ∘ σ then 1 else 0) = b.factorial := by
  classical
  rw [Finset.sum_comm]
  simp [Fintype.card_perm]

/-- The exact factorials left by a term with k covariance marks fit the
one-factorial-per-weighted-degree budget. -/
theorem mixed_factorial_budget {a b k : ℕ} (hk : k ≤ b) (hd : 1 ≤ a+2*b) :
    (a+2*k).factorial * b.factorial ≤ k.factorial * (a+2*b)^(a+2*b) := by
  let d := a+2*b
  let j := a+2*k
  have hj : j ≤ d := by dsimp [j,d]; omega
  have hb : b ≤ d := by dsimp [d]; omega
  have expbd : j+(b-k) ≤ d := by dsimp [j,d]; omega
  have hbdiv : k.factorial*b.descFactorial (b-k) = b.factorial := by
    simpa [Nat.sub_sub_self hk] using Nat.factorial_mul_descFactorial (Nat.sub_le b k)
  have fac : j.factorial ≤ d^j := (Nat.factorial_le_pow j).trans (pow_le_pow_left' hj j)
  have des : b.descFactorial (b-k) ≤ d^(b-k) :=
    (Nat.descFactorial_le_pow b (b-k)).trans (pow_le_pow_left' hb (b-k))
  calc
    j.factorial * b.factorial = k.factorial*(j.factorial*b.descFactorial (b-k)) := by
      rw [←hbdiv]; ring
    _ ≤ k.factorial*(d^j*d^(b-k)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul fac des)
    _ ≤ _ := by rw [←pow_add]; exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ hd expbd)

/-- Weak-composition count for choosing degrees on marked endpoints. -/
theorem scatter_composition_budget (j b : ℕ) :
    j.multichoose b ≤ 2^(j+b) := by
  rw [Nat.multichoose_eq]
  by_cases h : j+b-1 = 0
  · simp [h]
    cases b <;> simp
    exact Nat.one_le_pow _ _ (by decide)
  · exact (Nat.choose_le_two_pow _ _ (Nat.pos_of_ne_zero h)).le.trans
      (pow_le_pow_right₀ (by decide) (Nat.sub_le _ _))

abbrev normal : Measure ℝ := gaussianReal 0 1
def envelope (L x : ℝ) := exp ((1/65536:ℝ)*(1+x^2/L))-1
def eighth (x : ℝ) := exp (x^2/8)
def quarter (x : ℝ) := exp (x^2/4)

private theorem exp_increment (v : ℝ) : exp v-1 ≤ v*exp v := by
  have h := mul_le_mul_of_nonneg_right (Real.one_sub_le_exp_neg v) (exp_pos v).le
  rw [←exp_add,neg_add_cancel,exp_zero] at h
  linarith

private theorem exp_small {v : ℝ} (hv : v ≤ 1/2) : exp v ≤ 2 := by
  have := exp_increment v
  have := mul_le_mul_of_nonneg_right hv (exp_pos v).le
  linarith

theorem envelope_nonneg {L : ℝ} (hL : 1≤L) (x : ℝ) : 0≤envelope L x := by
  unfold envelope
  have : 0≤x^2/L := div_nonneg (sq_nonneg _) (by linarith)
  linarith [Real.one_le_exp (show 0≤(1/65536:ℝ)*(1+x^2/L) by positivity)]

theorem envelope_tail {L : ℝ} (hL : 1≤L) (x : ℝ) :
    envelope L x ≤ 1/16+exp (-4*L)*quarter x := by
  let v := (1/65536:ℝ)*(1+x^2/L)
  change exp v-1 ≤ _
  have hpos : 0<L := by linarith
  by_cases hx : x^2 ≤ 64*L
  · have ht : x^2/L ≤ 64 := (div_le_iff₀ hpos).2 hx
    have hv : v≤65/65536 := by dsimp [v]; linarith
    have vs : exp v≤2 := exp_small (by linarith)
    have m := mul_le_mul_of_nonneg_right hv (exp_pos v).le
    have hp : 0≤exp (-4*L)*quarter x := by unfold quarter; positivity
    linarith [exp_increment v]
  · have ht : x^2/L ≤ x^2 := (div_le_iff₀ hpos).2 (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hL)])
    have hv : v ≤ -4*L+x^2/4 := by dsimp [v]; push_neg at hx; linarith
    have A := exp_le_exp.mpr hv
    rw [exp_add] at A
    unfold quarter; linarith

theorem envelope_global {L : ℝ} (hL : 1≤L) (x : ℝ) :
    envelope L x ≤ (48/65536:ℝ)*eighth x := by
  let v := (1/65536:ℝ)*(1+x^2/L)
  have hpos : 0<L := by linarith
  have ht : x^2/L ≤ x^2 := (div_le_iff₀ hpos).2 (by nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hL)])
  have h1 : v ≤ 1/65536+x^2/16 := by dsimp [v]; nlinarith [sq_nonneg x]
  have h2 : v ≤ (16/65536:ℝ)*exp (x^2/16) := by
    dsimp [v]; linarith [add_one_le_exp (x^2/16)]
  have h3 : exp v ≤ 2*exp (x^2/16) := by
    calc exp v ≤ exp (1/65536+x^2/16) := exp_le_exp.mpr h1
         _ = exp (1/65536)*exp (x^2/16) := exp_add _ _
         _ ≤ _ := mul_le_mul_of_nonneg_right (exp_small (by norm_num)) (exp_pos _).le
  have h4 := mul_le_mul h2 h3 (exp_pos v).le (by positivity)
  have id : exp (x^2/16)*exp (x^2/16)=eighth x := by rw [←exp_add]; unfold eighth; congr 1; ring
  change exp v-1≤_
  nlinarith [exp_increment v, show 0<eighth x from exp_pos _]

theorem quarter_mass : (∫x:ℝ,quarter x ∂normal)=sqrt 2 := by
  unfold normal quarter
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal)≠0)]
  change (∫x:ℝ, gaussianPDFReal 0 1 x*exp (x^2/4))=_
  have fact (x:ℝ) : gaussianPDFReal 0 1 x*exp (x^2/4) =
      (sqrt (2*π))⁻¹*exp (-(1/4)*x^2) := by
    simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,mul_assoc,←exp_add]
    congr 2; ring
  simp_rw [fact]
  rw [integral_const_mul,integral_gaussian]
  have hj : π / (1/4) = 2*(2*π) := by ring
  rw [hj,sqrt_mul (by norm_num)]
  field_simp [ne_of_gt (Real.sqrt_pos.2 (show 0<2*π by positivity))]

theorem quarter_integrable : Integrable quarter normal := by
  by_contra h
  have z := integral_undef h
  linarith [quarter_mass,show 0<sqrt 2 by positivity]

private theorem eighth_sq (x : ℝ) : (eighth x)^2 = quarter x := by
  rw [eighth,pow_two,←exp_add,quarter]; congr 1; ring

theorem eighth_memLp : MemLp eighth 2 normal := by
  apply (memLp_two_iff_integrable_sq (Continuous.aestronglyMeasurable (by unfold eighth; fun_prop))).2
  simpa only [eighth_sq] using quarter_integrable

theorem envelope_integrable {L : ℝ} (hL : 1≤L) : Integrable (envelope L) normal := by
  have hi := (eighth_memLp.integrable (by norm_num : (1:ℝ≥0∞)≤2)).const_mul (48/65536:ℝ)
  apply hi.mono' (Continuous.aestronglyMeasurable (by unfold envelope; fun_prop))
  apply ae_of_all; intro x
  rw [Real.norm_of_nonneg (envelope_nonneg hL x)]
  exact envelope_global hL x

private theorem quarter_set (I : Set ℝ) : ∫x in I,quarter x ∂normal ≤ 2 := by
  have h := setIntegral_mono_set (s:=I) (t:=Set.univ) (μ:=normal) quarter_integrable.integrableOn
    (ae_of_all _ fun x=> (exp_pos (x^2/4)).le)
    (ae_of_all _ fun x _=> Set.mem_univ x)
  rw [setIntegral_univ,quarter_mass] at h
  exact h.trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)])

theorem envelope_integral_tail {L : ℝ} (hL : 1≤L) (I : Set ℝ) :
    ∫x in I,envelope L x ∂normal ≤ normal.real I/16 + 2*exp (-4*L) := by
  have h := integral_mono (μ:=normal.restrict I) (envelope_integrable hL).restrict
    ((integrable_const (1/16:ℝ)).add (quarter_integrable.restrict.const_mul (exp (-4*L))))
    (envelope_tail hL)
  change (∫x in I,envelope L x ∂normal) ≤ ∫x in I,1/16+exp (-4*L)*quarter x ∂normal at h
  rw [integral_add (integrable_const _) (quarter_integrable.restrict.const_mul _),setIntegral_const,
    smul_eq_mul,integral_const_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left (quarter_set I) (exp_pos (-4*L)).le]

theorem envelope_integral_global {L : ℝ} (hL : 1≤L) (I : Set ℝ) :
    ∫x in I,envelope L x ∂normal ≤ sqrt (normal.real I)/8 := by
  let μ := normal.restrict I
  have cauchy := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (f:=fun _=>1) (g:=eighth) (ae_of_all _ fun _=>by norm_num)
    (ae_of_all _ fun x=>(exp_pos (x^2/8)).le) (by simpa using (memLp_const (μ:=μ) (p:=2) (1:ℝ)))
    (by simpa [μ] using eighth_memLp.restrict I)
  simp only [one_mul,one_rpow,one_pow,Real.rpow_two,←Real.sqrt_eq_rpow,eighth_sq] at cauchy
  change (∫x in I,eighth x ∂normal) ≤ sqrt (∫x in I,(1:ℝ) ∂normal)*
    sqrt (∫x in I,quarter x ∂normal) at cauchy
  rw [setIntegral_const,smul_eq_mul,mul_one] at cauchy
  have hq : sqrt (∫x in I,quarter x ∂normal) ≤ 2 :=
    (Real.sqrt_le_sqrt (quarter_set I)).trans (by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)])
  have ei := eighth_memLp.integrable (by norm_num : (1:ℝ≥0∞)≤2)
  have h := integral_mono (μ:=μ) (envelope_integrable hL).restrict
    (ei.restrict.const_mul (48/65536:ℝ)) (envelope_global hL)
  rw [integral_const_mul] at h
  nlinarith [mul_le_mul_of_nonneg_left hq (sqrt_nonneg (normal.real I)),
    sqrt_nonneg (normal.real I)]

/-- If an unsigned local series is controlled by integrating its centered
terms on either side, this concrete Gaussian estimate gives the required
square-root localization and a dimension-summable exceptional factor. -/
theorem gaussian_series_factor {L N : ℝ} (hL : 1≤L) {I : Set ℝ} (hI : MeasurableSet I)
    (hin : N ≤ normal.real I + ∫x in I,envelope L x ∂normal)
    (hout : N ≤ normal.real I + ∫x in Iᶜ,envelope L x ∂normal) :
    N ≤ sqrt (normal.real I)*(1+4*exp (-4*L)) := by
  let h := normal.real I
  have h0 : 0≤h := ENNReal.toReal_nonneg
  have h1 : h ≤ 1 := by
    have := measureReal_mono (μ:=normal) (Set.subset_univ I); simpa [h] using this
  have hs := sq_sqrt h0
  have hp := sqrt_nonneg h
  have hr : 0≤exp (-4*L) := (exp_pos _).le
  by_cases hh : h ≤ 1/2
  · have v : sqrt h≤7/8 := by nlinarith
    have t := envelope_integral_global hL I
    change N ≤ h+_ at hin
    change _ ≤ sqrt h/8 at t
    change N ≤ sqrt h*(1+4*exp (-4*L))
    nlinarith [mul_nonneg hp (sub_nonneg.mpr v),mul_nonneg hp hr]
  · have v : 1/2≤sqrt h := by nlinarith
    have w : sqrt h≤1 := by nlinarith
    have t := envelope_integral_tail hL Iᶜ
    rw [measureReal_compl hI] at t
    simp only [measureReal_def, measure_univ, ENNReal.toReal_one] at t
    change _ ≤ (1-h)/16+2*exp (-4*L) at t
    change N ≤ h+_ at hout
    change N ≤ sqrt h*(1+4*exp (-4*L))
    nlinarith [mul_nonneg (sub_nonneg.mpr w) (show 0≤15*sqrt h-1 by linarith),
      mul_nonneg (show 0≤4*sqrt h-2 by linarith) hr]

end SelfNormalized.GrowingGaussian
