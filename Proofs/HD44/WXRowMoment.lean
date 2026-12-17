import HD44.WXRowDef
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
open Uniform.Cubic.Weighted
open Wild45 (W₁ W₂ Weight)
set_option maxHeartbeats 2000000
variable {n : ℕ} {ν : ProbabilityMeasure ℝ}
theorem fitted_raw_int (wt : Weight ν) (k : ℕ) :
    Integrable (fun w : ℝ => (w:ℂ)^k) (ν : Measure ℝ) := by
  simp only [← Complex.ofReal_pow]
  exact (wt.int (show Continuous fun w : ℝ => w^k by fun_prop)).ofReal

theorem fitted_raw (ν : ProbabilityMeasure ℝ) (k : ℕ) :
    (∫ w,(w:ℂ)^k ∂(ν:Measure ℝ)) = (Wild45.raw ν k:ℂ) := by
  simp only [← Complex.ofReal_pow, integral_complex_ofReal, Wild45.raw]

theorem fitted_poly_avg (wt : Weight ν) (k j : ℕ) (b c d : ℂ)
    (p : ℝ → ℂ) (hp : ∀ w,p w = b*(w:ℂ)^k + c*(w:ℂ)^j + d) :
    (∫ w,p w ∂(ν:Measure ℝ)) = b*(Wild45.raw ν k:ℂ) + c*(Wild45.raw ν j:ℂ) + d := by
  have ik := (fitted_raw_int wt k).const_mul b
  have ij := (fitted_raw_int wt j).const_mul c
  have isum : Integrable (fun w : ℝ => b*(w:ℂ)^k + c*(w:ℂ)^j) (ν:Measure ℝ) := ik.add ij
  simp_rw [hp]
  rw [integral_add isum (integrable_const d),integral_add ik ij,
    integral_const_mul,integral_const_mul,integral_const,measureReal_univ_eq_one,one_smul,
    fitted_raw,fitted_raw]

theorem fittedX_mean (wt : Weight ν) (a : ℂ) :
    (∫ w,fittedX a w ∂(ν:Measure ℝ)) = 0 := by
  have m : Wild45.raw ν 1 = 0 := by simpa only [Wild45.raw,pow_one] using wt.mean
  have i := fitted_raw ν 1
  rw [m,Complex.ofReal_zero] at i
  simp only [pow_one] at i
  simp only [fittedX,integral_const_mul,i,mul_zero]

theorem fitted_row_moments (wt : Weight ν) (a v : ℂ) :
    a2 (ν:Measure ℝ) (fittedX a) (fittedY v) = a^2/2 ∧
    a3 (ν:Measure ℝ) (fittedX a) (fittedY v) 0 = a^3/6+a*v ∧
    a4 (ν:Measure ℝ) (fittedX a) (fittedY v) 0 0 =
      (Wild45.raw ν 4:ℂ)*a^4/24+((Wild45.raw ν 4:ℂ)-1)*(a^2*v/2+v^2/2) := by
  have m : Wild45.raw ν 1 = 0 := by simpa only [Wild45.raw,pow_one] using wt.mean
  unfold a2 a3 a4
  refine ⟨?_,?_,?_⟩
  · refine (fitted_poly_avg wt 2 2 (a^2/2+v) 0 (-v) _ ?_).trans ?_
    · intro w
      simp only [p2,fittedX,fittedY]
      ring
    · rw [wt.square,Complex.ofReal_one]
      ring
  · refine (fitted_poly_avg wt 3 1 (a^3/6+a*v) (-a*v) 0 _ ?_).trans ?_
    · intro w
      simp only [p3,fittedX,fittedY,Pi.zero_apply]
      ring
    · rw [wt.cube,m,Complex.ofReal_one,Complex.ofReal_zero]
      ring
  · refine (fitted_poly_avg wt 4 2 (a^4/24+a^2*v/2+v^2/2) (-a^2*v/2-v^2) (v^2/2) _ ?_).trans ?_
    · intro w
      simp only [p4,fittedX,fittedY,Pi.zero_apply]
      ring
    · rw [wt.square,Complex.ofReal_one]
      ring

theorem fitted_row_coeff (hv : ν = W₁ ∨ ν = W₂) (a v : ℂ) :
    a2 (ν:Measure ℝ) (fittedX a) (fittedY v) = a^2/2 ∧
    a3 (ν:Measure ℝ) (fittedX a) (fittedY v) 0 = a^3/6+a*v ∧
    a4 (ν:Measure ℝ) (fittedX a) (fittedY v) 0 0 =
      (Wild45.raw ν 4:ℂ)*a^4/24+((Wild45.raw ν 4:ℂ)-1)*(a^2*v/2+v^2/2) := by
  apply fitted_row_moments _ a v
  rcases hv with rfl|rfl
  · exact Wild45.weight1
  · exact Wild45.weight2

end HD44.Six.Counts.SparseRank.Tiles
