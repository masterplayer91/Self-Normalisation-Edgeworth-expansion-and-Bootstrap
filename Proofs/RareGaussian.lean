import Self_Normalized_Bootstrap

/-! Relative bounds for shifted standard Gaussian measures on a rare event.
The event may be the inverse image of an orthant by a Gram factor. -/
noncomputable section
namespace SelfNormalized.RareGaussian
open MeasureTheory ProbabilityTheory Set Real
open scoped BigOperators ENNReal
open SelfNormalized.Occupancy
variable {k : ℕ}

private theorem exp_integrable (v : Fin k → ℝ) (t : ℝ) :
    Integrable (fun x => exp (t * aff 0 v x)) (gaussianColumn k) := by
  by_contra h
  have e := congrFun (affine_mgf 0 v) t
  simp only [mgf, integral_undef h] at e
  exact (exp_ne_zero _) e.symm

private theorem exp_majorant {x a t : ℝ} (ht : 1 ≤ t) :
    exp x ≤ exp a + exp (a-t*a) * exp (t*x) := by
  by_cases hx : x ≤ a
  · exact le_trans (exp_le_exp.mpr hx) (le_add_of_nonneg_right (by positivity))
  · rw [← exp_add]
    have hxa : 0 ≤ x-a := sub_nonneg.mpr (le_of_not_ge hx)
    have hmul := mul_nonneg (sub_nonneg.mpr ht) hxa
    exact le_trans (exp_le_exp.mpr (by nlinarith : x ≤ a-t*a+t*x)) (le_add_of_nonneg_left (exp_pos a).le)

theorem rare_affine_integral (v : Fin k → ℝ) (E : Set (Fin k → ℝ))
    (hE : MeasurableSet E) {P : ℝ} (hp : P = (gaussianColumn k).real E)
    (hP : 0 < P) (hP1 : P ≤ 1) :
    (∫ x in E, exp (aff 0 v x) ∂gaussianColumn k) ≤
      2 * P * exp (1 + (2 - log P) * var v / 2) := by
  set t := 2 - log P with htdef
  have ht : 1 ≤ t := by have hl := Real.log_nonpos hP.le hP1; dsimp [t]; linarith
  set a := 1 + t * var v / 2 with hadef
  have g1 := exp_integrable v 1
  simp only [one_mul] at g1
  have g2 := exp_integrable v t
  have hm := setIntegral_mono_on (μ := gaussianColumn k) g1.integrableOn
    ((integrable_const (exp a)).add (g2.const_mul (exp (a-t*a)))).integrableOn hE
    (fun x _ => exp_majorant (x := aff 0 v x) (a := a) ht)
  simp only [Pi.add_apply] at hm
  rw [integral_add (integrable_const _) ((g2.const_mul _).integrableOn),
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
      integral_const_mul] at hm
  have hi := setIntegral_le_integral (μ := gaussianColumn k) (s := E) g2
    (ae_of_all _ fun _ => (exp_pos _).le)
  have hx := congrFun (affine_mgf 0 v) t
  change (∫ x, exp (t * aff 0 v x) ∂gaussianColumn k) = _ at hx
  simp only [mul_zero, zero_add] at hx
  have hz : exp (a - t*a) * exp (t^2 * var v / 2) = exp a * exp (-t) := by
    rw [← exp_add, ← exp_add]; congr 1; dsimp [a]; ring
  have he : exp (-t) ≤ P := by
    rw [← Real.exp_log hP]; apply exp_le_exp.mpr; dsimp [t]; linarith
  rw [hx] at hi
  calc
    _ ≤ (gaussianColumn k).real E * exp a +
        exp (a-t*a) * (∫ x in E, exp (t * aff 0 v x) ∂gaussianColumn k) := hm
    _ ≤ P * exp a + exp (a-t*a) * exp (t^2 * var v / 2) := by
        rw [hp]; gcongr
    _ ≤ 2 * P * exp a := by rw [hz]; nlinarith [mul_le_mul_of_nonneg_left he (exp_pos a).le]

/-- Shift transform of a Gaussian event.  The imaginary cross term belongs to
the phase and makes no contribution to the modulus. -/
def wickIntegrand (v w : Fin k → ℝ) (x : Fin k → ℝ) : ℂ :=
  Complex.exp ⟨aff 0 v x - (var v - var w) / 2,
    aff 0 w x - ∑ i, v i * w i⟩

theorem rare_wick_integral (v w : Fin k → ℝ) (E : Set (Fin k → ℝ))
    (hE : MeasurableSet E) {P : ℝ} (hp : P = (gaussianColumn k).real E)
    (hP : 0 < P) (hP1 : P ≤ 1) :
    ‖∫ x in E, wickIntegrand v w x ∂gaussianColumn k‖ ≤
      2 * P * exp (1 + ((2 - log P) * var v + var w) / 2) := by
  have hv : 0 ≤ var v := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  have hz (x : Fin k → ℝ) : ‖wickIntegrand v w x‖ =
      exp ((var w-var v)/2) * exp (aff 0 v x) := by
    rw [wickIntegrand, Complex.norm_exp, ← exp_add]; congr 1
    dsimp; ring
  have h := norm_integral_le_integral_norm (μ := (gaussianColumn k).restrict E) (wickIntegrand v w)
  simp only [hz, integral_const_mul] at h
  apply h.trans
  have hi := rare_affine_integral v E hE hp hP hP1
  calc
    _ ≤ exp ((var w-var v)/2) * (2 * P * exp (1 + (2-log P)*var v/2)) :=
      mul_le_mul_of_nonneg_left hi (exp_pos _).le
    _ = (2*P)*exp ((var w-var v)/2 + (1+(2-log P)*var v/2)) := by rw [exp_add ((var w-var v)/2)]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      linarith

/-- A polydisc estimate with the same probability as the event on the
right.  Neither the ambient dimension nor the number of active faces
appears in the constant. -/
theorem bounded_wick (v w : Fin k → ℝ) (E : Set (Fin k → ℝ))
    (hE : MeasurableSet E) {P : ℝ} (hp : P = (gaussianColumn k).real E)
    (hP : 0 < P) (hP1 : P ≤ 1) (hr : (2-log P) * (var v + var w) ≤ 1) :
    ‖∫ x in E, wickIntegrand v w x ∂gaussianColumn k‖ ≤ 2 * exp (3/2) * P := by
  have ht : 1 ≤ 2-log P := by have hl := log_nonpos hP.le hP1; linarith
  have hw : 0 ≤ var w := Finset.sum_nonneg fun i _ => sq_nonneg (w i)
  apply (rare_wick_integral v w E hE hp hP hP1).trans
  calc
    _ ≤ 2 * P * exp (3/2) := by
      gcongr
      nlinarith [mul_nonneg (sub_nonneg.mpr ht) hw]
    _ = _ := by ring

end SelfNormalized.RareGaussian
