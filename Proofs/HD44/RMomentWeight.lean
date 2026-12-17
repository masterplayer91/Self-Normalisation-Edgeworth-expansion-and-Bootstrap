import HD44.GaussianRelative
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators ContDiff Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tilt.Jet
open OrdinaryWildThreeHalves (Vec)
open Winner (dot freq)
set_option maxHeartbeats 1500000
set_option linter.unusedSectionVars false
variable {m k : ℕ} [NeZero m] {S : Set (Vec m)} {h : Vec m} {c B L q : ℝ}


def auxiliaryMoment := ∫ x : ℝ, |x|^12 ∂N

theorem aux_integrable : Integrable (fun x : ℝ => |x|^12) N := by
  refine (gauss_int.const_mul ((8:ℝ)^6 * (Nat.factorial 6:ℝ))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun x => ?_)
  have e := Laplace.poly_exp 6 (x^2) 0 (sq_nonneg x) (by positivity)
  rw [exp_zero,mul_one,←pow_mul,show (2:ℕ)*6=12 by decide] at e
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |x|^12),
    Even.pow_abs (by decide : Even 12)]
  exact e

theorem mask_integrable (ms : MeasurableSet S) :
    Integrable (S.indicator (fun _ => (1:ℝ))) (freq m) :=
  (integrable_const _).indicator ms

theorem marked_weight (ms : MeasurableSet S) (i : Fin 3) :
    Integrable (fun z => mask S z * |weight i z|^12) (law m) ∧
    (∫ z, mask S z * |weight i z|^12 ∂law m) ≤
      (1 + |auxiliaryMoment|) * (freq m).real S := by
  have onex := integrable_const (μ:=N) (1:ℝ)
  have ix := mask_integrable ms
  have ih : Integrable (fun z => mask S z * |weight i z|^12) (law m) := by
    fin_cases i
    · simpa [mask,weight,Pi.one_def] using onex.mul_prod (onex.mul_prod ix)
    · simpa [mask,weight,Pi.one_def,mul_comm] using aux_integrable.mul_prod (onex.mul_prod ix)
    · simpa [mask,weight,Pi.one_def,mul_comm] using onex.mul_prod (aux_integrable.mul_prod ix)
  refine ⟨ih,?_⟩
  rw [triple ih]
  have id : ∫ z, S.indicator (1:Vec m → ℝ) z ∂freq m = (freq m).real S :=
    integral_indicator_one ms
  have paid := mul_le_mul_of_nonneg_right
    ((le_abs_self auxiliaryMoment).trans (le_add_of_nonneg_left zero_le_one))
    (measureReal_nonneg (μ:=freq m) (s:=S))
  fin_cases i
  · simpa [mask,weight,id] using
      (le_mul_of_one_le_left (measureReal_nonneg (μ:=freq m) (s:=S))
        (le_add_of_nonneg_right (a:=(1:ℝ)) (abs_nonneg auxiliaryMoment)))
  · simp only [mask,weight,Matrix.cons_val_one,Matrix.cons_val_zero,integral_mul_const,id,
      integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
    rw [mul_comm]
    change (∫ a : ℝ, ∫ _ : ℝ, |a|^12 ∂N ∂N) * (freq m).real S ≤ _
    simpa [auxiliaryMoment] using paid
  · simp only [mask,weight,Matrix.cons_val_one,Matrix.cons_val_zero,Matrix.cons_val_fin_one,
      integral_mul_const,id,integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul]
    rw [mul_comm]
    change (∫ _ : ℝ, ∫ a : ℝ, |a|^12 ∂N ∂N) * (freq m).real S ≤ _
    simpa [auxiliaryMoment] using paid

end HD44.Six.Counts.SparseRank.Tilt.Jet
