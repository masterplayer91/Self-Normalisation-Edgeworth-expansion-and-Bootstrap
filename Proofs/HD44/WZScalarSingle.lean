import HD44.WZScalarTaylor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}


local notation "L" => 𝓝[≠] (0:ℝ)
namespace Scalar

theorem twice : Tendsto (fun t : ℝ => 2*t) L L := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using (show Tendsto id L (𝓝 0) from tendsto_id.mono_left nhdsWithin_le_nhds).const_mul 2
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero (by norm_num) ht

theorem four_id (a x y c d h : ℂ) (hn : h ≠ 0) :
    (Complex.exp ((2*h)*a+y) + Complex.exp (-(2*h)*a+y) -
     4*(Complex.exp (h*a+x)+Complex.exp (-h*a+x)) + 6)/(24*h^4) =
    d + (4*((Complex.cosh ((2*h)*a)*Complex.exp y -
      (1+(2*h)^2*c+(2*h)^4*d))/(2*h)^4) -
      (Complex.cosh (h*a)*Complex.exp x-(1+h^2*c+h^4*d))/h^4)/3 := by
  field_simp
  simp only [Complex.cosh,Complex.exp_add,neg_mul]
  ring

theorem two_id (x y c d h : ℂ) (hn : h ≠ 0) :
    (y-2*x+1)/(2*h^2) =
    d + (2*((y-(1+(2*h)*c+(2*h)^2*d))/(2*h)^2) - (x-(1+h*c+h^2*d))/h^2) := by
  field_simp
  ring

end Scalar

theorem stencil4_limit (a : ℂ) (hx : QuadraticExp X U V) (h0 : X 0 = 0) :
    Tendsto (stencil4 (fun h => Complex.exp ((h:ℂ)*a + X (h^2))))
      L (𝓝 (c4 a U V)) := by
  have g := scalar4 a hx
  have w := ((((g.comp Scalar.twice).const_mul 4).sub g).div_const 3).const_add (c4 a U V)
  simp only [mul_zero,sub_zero,zero_div,add_zero] at w
  refine w.congr' ?_
  filter_upwards [Scalar.H_ne] with h hn
  simp only [Function.comp_def,stencil4,Complex.ofReal_mul,Complex.ofReal_neg,
    Complex.ofReal_zero,Complex.ofReal_ofNat,neg_sq,zero_pow (by decide : 2≠0),h0,
    zero_mul,add_zero,Complex.exp_zero,mul_one]
  exact (Scalar.four_id a (X (h^2)) (X ((2*h)^2)) (a^2/2+U) (c4 a U V) h hn).symm

theorem stencil22_limit (a : ℂ) (hx : QuadraticExp X U V) (h0 : X 0 = 0) :
    Tendsto (stencil22 (fun h => Complex.exp ((h:ℂ)*a^2/2 + X h)))
      L (𝓝 (c22 a U V)) := by
  have g := scalar22 a hx
  have w := (((g.comp Scalar.twice).const_mul 2).sub g).const_add (c22 a U V)
  simp only [mul_zero,sub_zero,add_zero] at w
  refine w.congr' ?_
  filter_upwards [Scalar.H_ne] with h hn
  simp only [Function.comp_def,stencil22,Complex.ofReal_mul,Complex.ofReal_zero,
    Complex.ofReal_ofNat,h0,zero_mul,zero_div,add_zero,Complex.exp_zero]
  exact (Scalar.two_id _ _ (a^2/2+U) (c22 a U V) h hn).symm

end HD44.Six.Counts.SparseRank.Tiles
