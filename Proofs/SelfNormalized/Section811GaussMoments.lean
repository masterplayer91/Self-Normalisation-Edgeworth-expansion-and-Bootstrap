/-
  §8.11, Gaussian exponential moments for the Edgeworth comparison measure.
  For `G ~ N(0,1)` and complex `z`:
  * `gauss_integrableExpSet`: every real exponential moment is finite;
  * `gauss_exp_moment`: `E[G^k e^{zG}] = P_k(z) e^{z²/2}` with `P_0 = 1`, `P_1 = z`,
    `P_2 = 1 + z²`, `P_3 = 3z + z³`;
  * `hermite_exp_moment`: `E[(G² - 1) e^{zG}] = z² e^{z²/2}`, `E[(G³ - 3G) e^{zG}] = z³ e^{z²/2}`.
  These identify the transforms of Hermite-weighted Gaussian rows with the polynomial terms of
  (W6), so that `Gaussian × (1 + cubic)` is the transform of an explicit signed measure.
-/
import SelfNormalized.Section811VectorDamping

open MeasureTheory Real Finset Complex ProbabilityTheory

noncomputable section

namespace OrdinaryWildThreeHalves
namespace Section811

theorem gauss_exp_integrable (t : ℝ) :
    Integrable (fun x : ℝ => Real.exp (t * x)) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun x => ENNReal.ofReal_lt_top)]
  simp only [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul]
  have h := ((integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).comp_sub_right t).const_mul
    ((Real.sqrt (2 * π * ((1 : NNReal) : ℝ)))⁻¹ * Real.exp (t ^ 2 / 2))
  refine h.congr (ae_of_all _ fun x => ?_)
  simp only
  rw [mul_assoc, ← Real.exp_add]
  conv_rhs => rw [mul_assoc, ← Real.exp_add]
  congr 2; push_cast; ring

theorem gauss_integrableExpSet : integrableExpSet id (gaussianReal 0 1) = Set.univ := by
  ext t; simp only [integrableExpSet, Set.mem_setOf_eq, Set.mem_univ, iff_true, id]
  exact gauss_exp_integrable t

/-- The polynomials `P_k`. -/
def gaussP : ℕ → ℂ → ℂ
  | 0 => fun _ => 1
  | 1 => fun z => z
  | 2 => fun z => 1 + z ^ 2
  | 3 => fun z => 3 * z + z ^ 3
  | _ => fun _ => 0

theorem hasDerivAt_gaussE (k : ℕ) (hk : k < 3) (z : ℂ) :
    HasDerivAt (fun z => gaussP k z * Complex.exp (z ^ 2 / 2))
      (gaussP (k + 1) z * Complex.exp (z ^ 2 / 2)) z := by
  have he : HasDerivAt (fun z : ℂ => Complex.exp (z ^ 2 / 2)) (z * Complex.exp (z ^ 2 / 2)) z := by
    have := ((hasDerivAt_pow 2 z).div_const 2).cexp
    convert this using 1; push_cast; ring
  interval_cases k
  · simp only [gaussP]
    convert he.const_mul (1 : ℂ) using 1 <;> simp
  · simp only [gaussP]
    convert (hasDerivAt_id z).mul he using 1; simp; ring
  · simp only [gaussP]
    convert ((hasDerivAt_pow 2 z).const_add 1).mul he using 1; simp; ring

theorem complexMGF_gauss_eq : complexMGF id (gaussianReal 0 1) = fun z => Complex.exp (z ^ 2 / 2) := by
  funext z
  rw [complexMGF_id_gaussianReal]; congr 1; push_cast; ring

theorem iteratedDeriv_gaussE (k : ℕ) (hk : k ≤ 3) :
    iteratedDeriv k (fun z : ℂ => Complex.exp (z ^ 2 / 2)) =
      fun z => gaussP k z * Complex.exp (z ^ 2 / 2) := by
  induction k with
  | zero => funext z; simp [gaussP]
  | succ k ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext z
    exact (hasDerivAt_gaussE k (by omega) z).deriv

/-- **Gaussian exponential moments.** -/
theorem gauss_exp_moment (k : ℕ) (hk : k ≤ 3) (z : ℂ) :
    ∫ x, (x : ℂ) ^ k * Complex.exp (z * x) ∂(gaussianReal 0 1) =
      gaussP k z * Complex.exp (z ^ 2 / 2) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [gauss_integrableExpSet, interior_univ]; exact Set.mem_univ _
  have := iteratedDeriv_complexMGF hz k
  rw [complexMGF_gauss_eq, iteratedDeriv_gaussE k hk] at this
  simpa using this.symm

theorem gauss_pow_exp_integrable (k : ℕ) (z : ℂ) :
    Integrable (fun x : ℝ => (x : ℂ) ^ k * Complex.exp (z * x)) (gaussianReal 0 1) := by
  have hz : z.re ∈ interior (integrableExpSet id (gaussianReal 0 1)) := by
    rw [gauss_integrableExpSet, interior_univ]; exact Set.mem_univ _
  simpa using integrable_pow_mul_cexp_of_re_mem_interior_integrableExpSet hz k

/-- **Hermite exponential moments.** -/
theorem hermite_exp_moment (z : ℂ) :
    (∫ x, ((x : ℂ) ^ 2 - 1) * Complex.exp (z * x) ∂(gaussianReal 0 1) =
        z ^ 2 * Complex.exp (z ^ 2 / 2)) ∧
      (∫ x, ((x : ℂ) ^ 3 - 3 * x) * Complex.exp (z * x) ∂(gaussianReal 0 1) =
        z ^ 3 * Complex.exp (z ^ 2 / 2)) := by
  have i := fun k (_ : k ≤ 3) => gauss_pow_exp_integrable k z
  have m := fun k (hk : k ≤ 3) => gauss_exp_moment k hk z
  constructor
  · simp_rw [sub_mul, one_mul]
    have i0 := i 0 (by norm_num); simp only [pow_zero, one_mul] at i0
    have m0 := m 0 (by norm_num); simp only [pow_zero, one_mul] at m0
    rw [integral_sub (i 2 (by norm_num)) i0, m 2 (by norm_num), m0]
    simp [gaussP]; ring
  · simp_rw [sub_mul, mul_assoc]
    have i1 := i 1 (by norm_num); simp only [pow_one] at i1
    have m1 := m 1 (by norm_num); simp only [pow_one] at m1
    have i3 := i 3 (by norm_num)
    rw [integral_sub i3 (i1.const_mul 3), integral_const_mul, m 3 (by norm_num), m1]
    simp [gaussP]; ring

end Section811
end OrdinaryWildThreeHalves
