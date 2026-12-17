import HD44.WZScalarSingle
import HD44.WZScalarMixed
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}


theorem Scalar.combine (f : ℝ → ℝ → ℂ) (a b P T Q Z W : ℂ) (h : ℝ)
    (hn : (h:ℂ) ≠ 0) :
    stencil33 f h = c33 a b P T Z +
      (Scalar.rem f a b P T Q Z W 2 2 h - 2*Scalar.rem f a b P T Q Z W 2 1 h -
       2*Scalar.rem f a b P T Q Z W 1 2 h + 4*Scalar.rem f a b P T Q Z W 1 1 h)/36 := by
  rw [Scalar.odd_id]
  simp only [Scalar.rem,one_mul,Complex.ofReal_one,Complex.ofReal_ofNat]
  linear_combination ((36*(h:ℂ)^6)⁻¹)*Scalar.pol_id a b P T Q Z W h +
    (c33 a b P T Z)*(mul_inv_cancel₀ (pow_ne_zero 6 hn))

/-- The paired third-order stencils retain precisely the (3,3)
coefficient, including the mixed quadratic chart correction. -/
theorem stencil33_limit (a b : ℂ) {F : ℝ → ℝ → ℂ}
    (hx : ∀ s t : ℝ,QuadraticExp (fun r => F (r*s^2) (r*t^2))
      ((s:ℂ)^2*P+(t:ℂ)^2*T) ((s:ℂ)^4*Q+(s:ℂ)^2*(t:ℂ)^2*Z+(t:ℂ)^4*W)) :
    Tendsto (stencil33 (fun s t => Complex.exp ((s:ℂ)*a+(t:ℂ)*b+F (s^2) (t^2))))
      (𝓝[≠] (0:ℝ)) (𝓝 (c33 a b P T Z)) := by
  have e := Scalar.rem_zero a b hx
  have u := ((e 2 2).sub ((e 2 1).const_mul 2)).sub ((e 1 2).const_mul 2)
  have w := ((u.add ((e 1 1).const_mul 4)).div_const 36).const_add (c33 a b P T Z)
  simp only [mul_zero,sub_zero,add_zero,zero_div] at w
  refine w.congr' ?_
  filter_upwards [Scalar.H_ne] with h hn
  exact (Scalar.combine (Scalar.twoExp a b F) a b P T Q Z W h hn).symm

end HD44.Six.Counts.SparseRank.Tiles
