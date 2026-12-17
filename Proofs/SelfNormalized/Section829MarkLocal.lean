import SelfNormalized.Section829MarkTaper
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds.Pop
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
open SelfNormalized.WildWeights SelfNormalized.Cramer
open SelfNormalized.Specification (liftGap momentBound standardRows spectralBounds correl)
set_option maxHeartbeats 1800000
variable {n p m k j : ℕ} {b ρ c M a t u s U B L d r H T η V κ : ℝ} {P : RowLaw p}
open SelfNormalized.CubeDensityChart
variable {x y d₀:Rows n p} {D K J A W:ℝ} {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}


def localizedMark (D:ℝ) (d₀:Rows n p) (f:Rows n p→ℝ) (x:Rows n p):ℝ:=
  mTaper D ‖shift d₀ x‖*f x

variable {f r₀:Rows n p→ℝ}
theorem local_dist (dp:0<D)
    (dist:∀x y, ‖shift d₀ x‖≤3*D → ‖shift d₀ y‖≤3*D →
      |f x-f y|≤L*‖nonlin x-nonlin y‖)
    (bound:∀x, ‖shift d₀ x‖≤3*D → |f x|≤B)
    (ln:0≤L) (bn:0≤B) (x y:Rows n p):
    |localizedMark D d₀ f x-localizedMark D d₀ f y|≤(L+B/D)*‖nonlin x-nonlin y‖:=by
  let φ:=fun x=>mTaper D ‖shift d₀ x‖
  have aux (x y) (hy:‖shift d₀ y‖≤3*D):
      |φ x*f x-φ y*f y|≤(L+B/D)*‖nonlin x-nonlin y‖:=by
    have c:|φ x| * |f x-f y|≤L*‖nonlin x-nonlin y‖:=by
      by_cases hx:‖shift d₀ x‖≤3*D
      · exact (mul_le_of_le_one_left (abs_nonneg _) (mTaper_le D _)).trans (dist x y hx hy)
      rw [show φ x=0 from mTaper_zero dp (not_le.mp hx),abs_zero,zero_mul]
      positivity
    have e:=mul_le_mul (mTaper_lip dp d₀ x y) (bound y hy) (abs_nonneg _) (by positivity)
    rw [show φ x*f x-φ y*f y=φ x*(f x-f y)+(φ x-φ y)*f y by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add c e).trans_eq (by ring)
  rcases le_or_gt ‖shift d₀ y‖ (3*D) with hy|hy
  · exact aux x y hy
  rcases le_or_gt ‖shift d₀ x‖ (3*D) with hx|hx
  · rw [abs_sub_comm,norm_sub_rev];exact aux y x hx
  rw [localizedMark,localizedMark,mTaper_zero dp hx,mTaper_zero dp hy,zero_mul,zero_mul,
    sub_zero,abs_zero]
  positivity

variable [NeZero n]

theorem local_size (dp:0<D) (an:0≤A)
    (size:∀x, ‖shift d₀ x‖≤3*D → |f x|≤A*√(sixthWidth x)) (x:Rows n p):
    |localizedMark D d₀ f x|≤A*√(sixthWidth x):=by
  rw [localizedMark,abs_mul]
  rcases le_or_gt ‖shift d₀ x‖ (3*D) with hx|hx
  · exact (mul_le_of_le_one_left (abs_nonneg _) (mTaper_le D _)).trans (size x hx)
  rw [mTaper_zero dp hx,abs_zero,zero_mul]
  positivity

theorem local_approx (dp:0<D) (bn:0≤B)
    (near:∀x, ‖shift d₀ x‖≤3*D → |f x-r₀ x|≤B*sixthWidth x)
    (far:∀x, 2*D<‖shift d₀ x‖ → r₀ x=0) (x:Rows n p):
    |localizedMark D d₀ f x-r₀ x|≤B*sixthWidth x:=by
  rw [localizedMark]
  rcases le_or_gt ‖shift d₀ x‖ (2*D) with hx|hx
  · rw [mTaper_one dp hx,one_mul];exact near x (by linarith)
  rw [far x hx,sub_zero,abs_mul]
  rcases le_or_gt ‖shift d₀ x‖ (3*D) with hy|hy
  · have h:=near x hy
    rw [far x hx,sub_zero] at h
    exact (mul_le_of_le_one_left (abs_nonneg _) (mTaper_le D _)).trans h
  rw [mTaper_zero dp hy,abs_zero,zero_mul]
  exact mul_nonneg bn (sixthWidth_pos x).le

#print axioms local_approx
#print axioms local_dist
end SelfNormalized.TwoRunBounds.Pop
end
