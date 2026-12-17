import Wild45.NormalTaylor
import Wild45.Reference
open Real MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal
noncomputable section
namespace Wild45
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
set_option maxHeartbeats 3200000
variable {q η a A r x b c d σ u v t s y : ℝ} {n p:ℕ} {ν : ProbabilityMeasure ℝ}

theorem globalStep {f g : ℝ → ℝ} (z : f 0 = 0)
    (df : ∀ y, HasDerivAt f (g y) y) (a : 0 ≤ A)
    (bd : ∀ y, |g y| ≤ A*|y|^n) (x : ℝ) : |f x| ≤ A*|x|^(n+1) := by
  have cf := continuous_iff_continuousAt.mpr fun y => (df y).continuousAt
  by_cases zero : x=0
  · simp [zero,z]
  have ex : ∃ w, |w| ≤ |x| ∧ f x = x * g w := by
    rcases lt_or_gt_of_ne zero with h|h
    · obtain ⟨w,hw,e⟩ := exists_hasDerivAt_eq_slope f g h cf.continuousOn (fun a _ => df a)
      rw [z,zero_sub,zero_sub,neg_div_neg_eq] at e
      refine ⟨w, ?_,?_⟩
      · rw [abs_of_neg hw.2,abs_of_neg h]; linarith [hw.1]
      · rw [e,mul_div_cancel₀ _ zero]
    · obtain ⟨w,hw,e⟩ := exists_hasDerivAt_eq_slope f g h cf.continuousOn (fun a _ => df a)
      rw [z,sub_zero,sub_zero] at e
      exact ⟨w,by rw [abs_of_pos hw.1,abs_of_pos h]; exact hw.2.le,
        by rw [e,mul_div_cancel₀ _ zero]⟩
  obtain ⟨w,l,e⟩ := ex
  rw [e,abs_mul,pow_succ,←mul_assoc,mul_comm |x|]
  exact mul_le_mul_of_nonneg_right ((bd w).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) l _) a)) (abs_nonneg _)

def Lφ : ℝ := 3*(√(2*Real.pi))⁻¹
theorem Lφpos : 0 < Lφ := by unfold Lφ;positivity

theorem D3_bound (x : ℝ) : |D3 x| ≤ Lφ := by
  unfold D3 Lφ
  rw [abs_mul,abs_of_pos (pos_pdf _),pdf_closed,show -(x^2)/2 = -(x^2/2) by ring,Real.exp_neg]
  have h : |x^2-1| ≤ 3*Real.exp (x^2/2) := by
    have := Real.add_one_le_exp (x^2/2)
    exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  apply (mul_le_mul_of_nonneg_right h (by positivity : (0:ℝ) ≤
    (√(2*Real.pi))⁻¹ * (Real.exp (x^2/2))⁻¹)).trans
  apply le_of_eq;field_simp;ring

theorem normal_bound (x y : ℝ) :
    |Φ (x+y) - Φ x - pdf x*y - (-x*pdf x)*y^2/2| ≤ Lφ * |y|^3 := by
  let g := fun z => -((x+z)*pdf (x+z)) - (-x*pdf x)
  let h := fun z => pdf (x+z)-pdf x - (-x*pdf x)*z
  have gd (z : ℝ) : HasDerivAt g (D3 (x+z)) z := by
    unfold g
    simp_rw [←neg_mul]
    simpa only [mul_one,D2,Function.comp_def] using ((derivative2 (x+z)).comp z ((hasDerivAt_id' z).const_add x )).sub_const (-x*pdf x)
  have gb : ∀ z, |g z| ≤ Lφ*|z|^1 :=
    globalStep (n:=0) (by simp [g]) gd Lφpos.le (by intro z;simpa using D3_bound (x+z))
  have hd (z : ℝ) : HasDerivAt h (g z) z := by
    convert (((pdf_derivative (x+z)).comp z ((hasDerivAt_id' z).const_add x)).sub_const (pdf x)).sub
      ((hasDerivAt_id' z).const_mul (-x*pdf x)) using 1
    simp [g];ring
  have hb : ∀ z, |h z| ≤ Lφ*|z|^2 := globalStep (by simp [h]) hd Lφpos.le gb
  apply globalStep (f:=fun z => Φ (x+z)-Φ x-pdf x*z-(-x*pdf x)*z^2/2)
    (by simp) _ Lφpos.le hb
  intro z
  convert ((((cdf_derivative (x+z)).comp z ((hasDerivAt_id' z).const_add x)).sub_const (Φ x)).sub
    ((hasDerivAt_id' z).const_mul (pdf x))).sub
    ((((hasDerivAt_id' z).pow 2).const_mul (-x*pdf x)).div_const 2) using 1
  simp [h];ring

theorem phi01 (t : ℝ) : 0 ≤ Φ t ∧ Φ t ≤ 1 :=
  ⟨measureReal_nonneg (μ:=N01) (s:=Set.Iic t), measureReal_le_one (μ:=N01) (s:=Set.Iic t)⟩

end Wild45
