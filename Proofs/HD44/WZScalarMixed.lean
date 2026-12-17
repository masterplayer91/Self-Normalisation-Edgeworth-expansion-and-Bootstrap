import HD44.WZScalarTaylor
open Real MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal BigOperators Classical
noncomputable section
namespace HD44.Six.Counts.SparseRank.Tiles
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false
variable {a b c d e f p q r s U V P T Q Z W : ℂ} {X : ℝ → ℂ}

namespace Scalar
variable {h F G : ℝ → ℂ}
local notation "L" => 𝓝[≠] (0:ℝ)


def odd (f : ℝ → ℝ → ℂ) (s t : ℝ) := (f s t - f (-s) t - f s (-t) + f (-s) (-t))/4

theorem odd_id (f : ℝ → ℝ → ℂ) (t : ℝ) :
    stencil33 f t = (odd f (2*t) (2*t) - 2*odd f (2*t) t -
      2*odd f t (2*t) + 4*odd f t t)/(36*(t:ℂ)^6) := by
  unfold stencil33 stencil3 odd
  ring

def twoExp (a b : ℂ) (F : ℝ → ℝ → ℂ) (s t : ℝ) :=
  Complex.exp ((s:ℂ)*a + (t:ℂ)*b + F (s^2) (t^2))

theorem odd_exp (a b : ℂ) (F : ℝ → ℝ → ℂ) (s t h : ℝ) :
    odd (twoExp a b F) (s*h) (t*h) =
      Complex.sinh ((h:ℂ)*((s:ℂ)*a))*Complex.sinh ((h:ℂ)*((t:ℂ)*b))*
        Complex.exp (F (h^2*s^2) (h^2*t^2)) := by
  simp only [odd,twoExp,Complex.ofReal_neg,Complex.ofReal_mul,neg_sq,mul_pow,
    neg_mul,Complex.exp_add,Complex.sinh]
  rw [mul_comm (s^2) (h^2),mul_comm (t^2) (h^2)]
  ring_nf

def pol (a b P T Q Z W s t h : ℂ) :=
  h^2*((s*a)*(t*b)) + h^4*mix4 (s*a) (t*b) (s^2*P+t^2*T) +
    h^6*mix6 (s*a) (t*b) (s^2*P+t^2*T) (s^4*Q+s^2*t^2*Z+t^4*W)

def c51 (a b P Q : ℂ) := b*(a^5/120 + a^3/6*P + a*(Q+P^2/2))

theorem mix4_scale (a b P T s t : ℂ) :
    mix4 (s*a) (t*b) (s^2*P+t^2*T) =
    s^3*t*((a^3/6+a*P)*b) + s*t^3*((b^3/6+b*T)*a) := by
  unfold mix4
  ring

theorem mix6_scale (a b P T Q Z W s t : ℂ) :
    mix6 (s*a) (t*b) (s^2*P+t^2*T) (s^4*Q+s^2*t^2*Z+t^4*W) =
    s^5*t * c51 a b P Q + s*t^5 * c51 b a T W + s^3*t^3*c33 a b P T Z := by
  unfold mix6 c51 c33
  ring

theorem pol_id (a b P T Q Z W h : ℂ) :
    pol a b P T Q Z W 2 2 h - 2*pol a b P T Q Z W 2 1 h -
      2*pol a b P T Q Z W 1 2 h + 4*pol a b P T Q Z W 1 1 h =
    36*h^6 * c33 a b P T Z := by
  simp only [pol,mix4_scale,mix6_scale]
  ring

def rem (f : ℝ → ℝ → ℂ) (a b P T Q Z W : ℂ) (s t h : ℝ) :=
  (odd f (s*h) (t*h) - pol a b P T Q Z W s t h)/(h:ℂ)^6

theorem rem_zero (a b : ℂ) {F : ℝ → ℝ → ℂ}
    (hx : ∀ s t : ℝ,QuadraticExp (fun r => F (r*s^2) (r*t^2))
      ((s:ℂ)^2*P+(t:ℂ)^2*T) ((s:ℂ)^4*Q+(s:ℂ)^2*(t:ℂ)^2*Z+(t:ℂ)^4*W))
    (s t : ℝ) :
    Tendsto (rem (twoExp a b F) a b P T Q Z W s t) L (𝓝 0) := by
  have g := scalar33 ((s:ℂ)*a) ((t:ℂ)*b) (hx s t)
  refine g.congr' ?_
  filter_upwards with h
  unfold rem
  rw [odd_exp]
  rfl

end Scalar
end HD44.Six.Counts.SparseRank.Tiles
