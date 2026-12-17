import HD44.Six
import HD44.Power
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators
noncomputable section
namespace HD44.Six
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 2200000
variable {n p k : ℕ} {a b c d C L M K κ η δ ρ R r s t u v w : ℝ} {P : RowLaw p}

open Wild45 (phi phase)
-- Symmetrization and integer dilation adapted from Section838FouGap.
variable {Ω : Type*} [MeasurableSpace Ω]
private theorem integrable_cos_phase {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) : Integrable (fun x => cos (f x)) μ :=
  (integrable_const (1:ℝ)).mono' ((continuous_cos.measurable.comp hf).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_cos_le_one (f x))

private theorem integrable_sin_phase {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) : Integrable (fun x => sin (f x)) μ :=
  (integrable_const (1:ℝ)).mono' ((continuous_sin.measurable.comp hf).aestronglyMeasurable) (Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_sin_le_one (f x))

/-- Probability-space symmetrization, including the normalizing constant 1. -/
theorem deficit_identity (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : Measurable f) :
    1-‖phi μ f‖^2 =
      ∫ z : Ω × Ω, 1 - cos (f z.1 - f z.2) ∂μ.prod μ := by
  have hz : Integrable (fun x => Complex.exp ((f x : ℂ)*Complex.I)) μ := by
    apply (integrable_const (1:ℝ)).mono' ((show Measurable (fun x => Complex.exp ((f x : ℂ) * Complex.I)) by fun_prop).aestronglyMeasurable)
    exact Filter.Eventually.of_forall fun x => by simp [Complex.norm_exp]
  have hr : (phi μ f).re = ∫ x, cos (f x) ∂μ := by
    simpa only [phi, RCLike.re_to_complex, Complex.exp_ofReal_mul_I_re] using (integral_re hz).symm
  have hi : (phi μ f).im = ∫ x, sin (f x) ∂μ := by
    simpa only [phi, RCLike.im_to_complex, Complex.exp_ofReal_mul_I_im] using (integral_im hz).symm
  have hc := integrable_cos_phase (μ:=μ) hf
  have hs := integrable_sin_phase (μ:=μ) hf
  simp_rw [cos_sub]
  rw [integral_sub (integrable_const (1:ℝ)) (show Integrable (fun z : Ω × Ω => cos (f z.1)*cos (f z.2) + sin (f z.1)*sin (f z.2)) (μ.prod μ) from (hc.mul_prod hc).add (hs.mul_prod hs)),
    integral_add (hc.mul_prod hc) (hs.mul_prod hs),
    integral_prod_mul (fun x => cos (f x)) (fun x => cos (f x)),
    integral_prod_mul (fun x => sin (f x)) (fun x => sin (f x)),Complex.sq_norm, Complex.normSq_apply, hr,hi]
  simp

private theorem sine_dilation (m : ℕ) (x : ℝ) : |sin (m*x)| ≤ m * |sin x| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul, sin_add]
    calc
      _ ≤ |sin (m*x)*cos x| + |cos (m*x)*sin x| := abs_add_le ..
      _ ≤ |sin (m*x)|+|sin x| := by
        rw [abs_mul,abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
          (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
      _ ≤ _ := by linarith

private theorem cos_dilation (m : ℕ) (x : ℝ) :
    1-cos (m*x) ≤ (m:ℝ)^2 * (1-cos x) := by
  have ident (y : ℝ) : 1-cos (2*y) = 2*(sin y)^2 := by
    rw [cos_two_mul']; linarith [sin_sq_add_cos_sq y]
  have h := pow_le_pow_left₀ (abs_nonneg _) (sine_dilation m (x/2)) 2
  rw [mul_pow, sq_abs, sq_abs] at h
  have h₁ : 1-cos ((m:ℝ)*x) = 2*(sin ((m:ℝ)*(x/2)))^2 := by
    convert ident ((m:ℝ)*(x/2)) using 2; ring
  have h₂ : 1-cos x = 2*(sin (x/2))^2 := by
    convert ident (x/2) using 2; ring
  rw [h₁,h₂]
  nlinarith [h]

theorem characteristic_deficit_dilation (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (m : ℕ) :
    1-‖phi μ (fun x => m * f x)‖^2 ≤ (m:ℝ)^2 * (1-‖phi μ f‖^2) := by
  rw [deficit_identity _ _ (by fun_prop : Measurable (fun x => (m:ℝ)*f x)), deficit_identity _ _ hf,
    ←integral_const_mul]
  have hi (g : Ω × Ω → ℝ) (hg : Measurable g) :
      Integrable (fun z => 1-cos (g z)) (μ.prod μ) :=
    (integrable_const _).sub (integrable_cos_phase hg)
  apply integral_mono (hi _ (by fun_prop)) ((hi _ (by fun_prop)).const_mul ((m:ℝ)^2))
  intro z
  change 1-cos ((m:ℝ)*f z.1-(m:ℝ)*f z.2) ≤ (m:ℝ)^2*(1-cos (f z.1-f z.2))
  rw [←mul_sub]
  exact cos_dilation m _


theorem char_le (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) :
    ‖phi μ f‖ ≤ 1 := by
  have h := norm_integral_le_of_norm_le (μ:=μ)
    (f:=fun x=>Complex.exp ((f x : ℂ)*Complex.I)) (integrable_const (μ:=μ) (1:ℝ))
      (ae_of_all _ fun x=>(Complex.norm_exp_ofReal_mul_I _).le)
  simpa [phi] using h

def gapConstant (b ρ : ℝ) := (1 - max ρ 0 ^ 2)/(b+1)^2
theorem gap_pos (bp : 0 < b) (ru : ρ < 1) : 0 < gapConstant b ρ := by
  have h : max ρ 0 < 1 := max_lt ru zero_lt_one
  have g : 0 ≤ max ρ 0 := le_max_right _ _
  exact div_pos (by nlinarith [mul_pos (sub_pos.mpr h) (by linarith : 0 < 1 + max ρ 0)]) (by positivity)

theorem from_far {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (fm : Measurable f) (bp : 0 < b) (up : 0 ≤ u)
    (far : ∀ m : ℕ, b ≤ m*u → ‖phi μ (fun x => m * f x)‖ ≤ ρ) :
    gapConstant b ρ * min 1 (u^2) ≤ 1 - ‖phi μ f‖^2 := by
  have nn : 0 ≤ 1 - ‖phi μ f‖^2 := by nlinarith [char_le μ f,norm_nonneg (phi μ f)]
  rcases up.eq_or_lt with hu|hu
  · simpa [←hu] using nn
  let v := min 1 u
  have vp : 0 < v := lt_min zero_lt_one hu
  have vu : v ≤ 1 := min_le_left ..
  let m : ℕ := ⌈b/v⌉₊
  have lb : b ≤ m * v := (div_le_iff₀ vp).mp (Nat.le_ceil _)
  have ub : (m:ℝ)*v ≤ b+1 := by
    have w := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (by positivity : 0 ≤ b/v)) vp
    rw [add_mul,div_mul_cancel₀ _ vp.ne',one_mul] at w
    exact w.le.trans (add_le_add le_rfl vu)
  have F := (far m (lb.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _)))).trans
    (le_max_left ρ 0)
  have S := characteristic_deficit_dilation μ f fm m
  have l : 1 - max ρ 0 ^ 2 ≤ (m:ℝ)^2 * (1 - ‖phi μ f‖^2) :=
    (sub_le_sub le_rfl (pow_le_pow_left₀ (norm_nonneg _) F 2)).trans S
  have e : min 1 (u^2) = v^2 := by
    unfold v
    rcases le_total 1 u with h|h
    · rw [min_eq_left h, min_eq_left (by nlinarith : 1 ≤ u^2),one_pow]
    · rw [min_eq_right h, min_eq_right (by nlinarith : u^2 ≤ 1)]
  unfold gapConstant
  rw [e,div_mul_eq_mul_div]
  apply (div_le_iff₀ (by positivity : 0 < (b+1)^2)).mpr
  refine (mul_le_mul_of_nonneg_right l (sq_nonneg v)).trans ?_
  have u2 := pow_le_pow_left₀ (by positivity) ub 2
  rw [mul_pow] at u2
  convert mul_le_mul_of_nonneg_left u2 nn using 1
  ring

theorem poly_gap (μ : Measure ℝ) [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (k : ℕ) (kp : 0 < k) :
    ∃ c : ℝ, 0 < c ∧ ∀ a : Fin k → ℝ, ∀ i,
      c*min 1 ((a i)^2) ≤ 1 - ‖phi μ (phase a)‖^2 := by
  obtain ⟨b,bp,h⟩ := Power.far μ hac k kp
  refine ⟨gapConstant b (1/2),gap_pos bp (by norm_num),?_⟩
  intro a i
  rw [← sq_abs (a i)]
  apply from_far (by unfold phase;fun_prop) bp (abs_nonneg _)
  intro m hm
  let v : Fin k → ℝ := fun j => m * a j
  have e : (fun x => (m:ℝ)*phase a x) = phase v := by
    funext x
    simp only [phase,v,mul_sum,mul_assoc]
  rw [e]
  refine h _ ((pow_le_pow_left₀ bp.le hm 2).trans ?_)
  rw [mul_pow,sq_abs,←mul_pow]
  exact single_le_sum (f:=fun j => (v j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

theorem lift_gap {t : (Fin p → Fin 5) → ℝ}
    (gap : liftGap P 4 b ρ) (bp : 0 < b) (up : 0 ≤ u)
    (energy : u^2 ≤ ∑ e ∈ liftIndices p 4, (t e)^2) :
    gapConstant b ρ * min 1 (u^2) ≤ 1 -
    ‖phi (P:Measure (Vec p)) (fun x => ∑ e ∈ liftIndices p 4,
           t e * ∏ j, x j ^ (e j:ℕ))‖^2 := by
  apply from_far (by fun_prop) bp up
  intro m hm
  let v := fun e => (m:ℝ) * t e
  have en : b^2 ≤ ∑ e ∈ liftIndices p 4,(v e)^2 := by
    refine (pow_le_pow_left₀ bp.le hm 2).trans ?_
    simp only [v,mul_pow,←mul_sum]
    exact mul_le_mul_of_nonneg_left energy (sq_nonneg _)
  have r := gap v en
  unfold phi
  simp only [v,mul_assoc,←mul_sum] at r
  simpa only [mul_comm Complex.I] using r

end HD44.Six
