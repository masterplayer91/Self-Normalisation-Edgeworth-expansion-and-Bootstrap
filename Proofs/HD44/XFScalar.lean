import HD44.WZFitted
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Pop
open OrdinaryWildThreeHalves (Vec)
open OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.Calibration.Base (sample)
open Mill Osc Osc.Retain
open Uniform.Cubic (On len extendI)
open MarkLF (Bdd)
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
namespace Annulus
variable {n p k : ℕ} [NeZero n] [NeZero p] {P : RowLaw p}
variable {b ρ M K κ E G L N A B t u a C q c T R H : ℝ}
variable {I : Finset (Fin p)} {θ z s : Vec p}
variable {Ω ι : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {f g : Ω → ℂ}


def load (a : ℝ) := exp (2*a) + exp (-(2*a)) - 2

lemma load_sq (a : ℝ) : load a = (exp a - exp (-a))^2 := by
  unfold load
  rw [two_mul,neg_add,exp_add,exp_add]
  have e := exp_add a (-a)
  rw [add_neg_cancel,exp_zero] at e
  linarith only [e]

lemma load_bound (a : ℝ) : (exp a-1)^2 ≤ load a ∧ a^2 ≤ load a := by
  rw [load_sq]
  have e := add_one_le_exp a
  have f := add_one_le_exp (-a)
  rcases le_total 0 a with h|h
  · have e₁ := one_le_exp h
    have f₁ := exp_le_one_iff.mpr (neg_nonpos.mpr h)
    exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) _,pow_le_pow_left₀ h (by linarith) _⟩
  · have e₁ := exp_le_one_iff.mpr h
    have f₁ := one_le_exp (neg_nonneg.mpr h)
    rw [←neg_sq (exp a-1),←neg_sq a,←neg_sq (exp a-exp (-a))]
    exact ⟨pow_le_pow_left₀ (by linarith) (by linarith) _,
      pow_le_pow_left₀ (by linarith) (by linarith) _⟩

lemma exp_norm_bound (z : ℂ) :
    ‖Complex.exp z - 1‖^2 ≤ 2*load z.re + 2*load z.im := by
  have s : |sin (z.im/2)| ≤ |z.im/2| := Real.abs_sin_le_abs
  have e : ‖Complex.exp (z.im*Complex.I)-1‖^2 ≤ z.im^2 := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,Complex.norm_exp]
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,mul_one,zero_mul,sub_zero,
      add_zero,exp_zero,Complex.normSq_one,map_one,Complex.exp_re]
    have c := Real.cos_two_mul' (z.im/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at c
    have ss := pow_le_pow_left₀ (abs_nonneg _) s 2
    simp only [sq_abs] at ss
    nlinarith [Real.sin_sq_add_cos_sq (z.im/2)]
  have b : ‖Complex.exp z - Complex.exp (z.im*Complex.I)‖^2 ≤ load z.re := by
    have eq : Complex.exp z - Complex.exp (z.im*Complex.I) =
        ((exp z.re - 1:ℝ):ℂ) * Complex.exp (z.im*Complex.I) := by
      rw [Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_exp,sub_mul,one_mul,
        ←Complex.exp_add,Complex.re_add_im]
    rw [eq,norm_mul,Complex.norm_exp,Complex.norm_real,Real.norm_eq_abs]
    simpa using (load_bound z.re).1
  have r := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le_norm_sub_add_norm_sub
    (Complex.exp z) (Complex.exp (z.im*Complex.I)) 1) 2
  nlinarith only [r,b,e,(load_bound z.im).2,sq_nonneg (‖Complex.exp z - Complex.exp (z.im*Complex.I)‖ -
    ‖Complex.exp (z.im*Complex.I)-1‖)]

lemma phase_bound (u z : ℂ) (hu : ‖u‖ = 1) :
    2*(u*Complex.exp z).re ≤ u.re + exp (2*z.re) + 4*load z.re + 4*load z.im := by
  have a : ‖u-1‖^2 = 2 - 2*u.re := by
    rw [←Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,hu]
    simp
    ring
  have b := Complex.re_le_norm ((u-1)*(Complex.exp z-1))
  rw [norm_mul] at b
  have d : ((u-1)*(Complex.exp z-1)).re = (u*Complex.exp z).re-u.re-(Complex.exp z).re+1 := by
    simp only [sub_mul,mul_sub,one_mul,mul_one,Complex.sub_re,Complex.one_re]
    ring
  have e := Complex.re_le_norm (Complex.exp z)
  rw [Complex.norm_exp] at e
  rw [two_mul z.re,exp_add]
  linarith only [d,e,b,a,sq_nonneg (exp z.re-1),sq_nonneg (‖u-1‖-2*‖Complex.exp z-1‖),
    exp_norm_bound z]

end Annulus
end HD44.Six.Counts.SparseRank.Pop
