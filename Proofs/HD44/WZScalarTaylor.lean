import HD44.WZScalarAlg
import HD44.WZScalarTrig
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}


open Scalar (E H S H_zero S_zero H_ne S_ne quadraticH quadraticS)
local notation "L" => 𝓝[≠] (0:ℝ)

theorem scalar4 (a : ℂ) (hx : QuadraticExp X U V) :
    Tendsto (fun t : ℝ =>
      (Complex.cosh ((t:ℂ)*a) * Complex.exp (X (t^2)) -
       (1+(t:ℂ)^2*(a^2/2+U)+(t:ℂ)^4*c4 a U V))/(t:ℂ)^4) L (𝓝 0) := by
  have w := (Scalar.cosh a).mul ((quadraticS hx).exp S_zero S_ne) S_zero S_ne
  unfold E Scalar.err S H at w
  refine w.congr' ?_
  filter_upwards with t
  unfold c4
  ring

theorem scalar22 (a : ℂ) (hx : QuadraticExp X U V) :
    Tendsto (fun t : ℝ =>
      (Complex.exp ((t:ℂ)*a^2/2+X t) -
       (1+(t:ℂ)*(a^2/2+U)+(t:ℂ)^2*c22 a U V))/(t:ℂ)^2) L (𝓝 0) := by
  have g : E H (fun t => (t:ℂ)*a^2/2+X t) 0 (a^2/2+U) V := by
    have l := quadraticH hx
    unfold E Scalar.err H at *
    refine l.congr' ?_
    filter_upwards with t
    ring
  have w := g.exp H_zero H_ne
  unfold E Scalar.err H at w
  refine w.congr' ?_
  filter_upwards with t
  unfold c22
  ring

theorem scalar33 (a b : ℂ) (hx : QuadraticExp X U V) :
    Tendsto (fun t : ℝ =>
      (Complex.sinh ((t:ℂ)*a) * Complex.sinh ((t:ℂ)*b) * Complex.exp (X (t^2)) -
       ((t:ℂ)^2*(a*b)+(t:ℂ)^4*mix4 a b U+(t:ℂ)^6*mix6 a b U V))/(t:ℂ)^6) L (𝓝 0) := by
  have w := ((Scalar.sinh a).mul (Scalar.sinh b) S_zero S_ne).mul
    ((quadraticS hx).exp S_zero S_ne) S_zero S_ne
  unfold E Scalar.err S H at w
  refine w.congr' ?_
  filter_upwards [H_ne] with t ht
  unfold H at ht
  unfold mix4 mix6
  rw [show (t:ℂ)^6 = ((t:ℂ)^2)^2*(t:ℂ)^2 by ring]
  conv_rhs => rw [mul_comm (((t:ℂ)^2)^2) ((t:ℂ)^2),← div_div]
  congr 1
  symm
  apply (div_eq_iff (pow_ne_zero 2 ht)).2
  rw [div_mul_div_comm,←sq,div_mul_eq_mul_div,sub_mul,div_mul_cancel₀ _ (pow_ne_zero 2 ht)]
  ring

end HD44.Six.Counts.SparseRank.Tiles
