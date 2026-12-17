import SelfNormalized.Section817FitDirect
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

def RealCap (ν : ProbabilityMeasure ℝ) (P : ProbabilityMeasure (Vec p)) (J : Fin k → Fin p)
    (x : Rows n p) (t H α : ℝ) :=
  ∀ θ : Vec k, energy θ ≤ k*H^2 →
    ‖tangentCF ν (contour θ 0) t J x‖ ≤ exp (bil (pop J P) θ θ/2) * α ^ k

/-- No restriction on the width of the retained block. A real MGF cap
and an extra geometric factor control the large-width branch. -/
theorem large_relative [NeZero n] {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ) (cp : 0 < c) (gap : ScalarGap ν c)
    (J : Fin k ↪ Fin p) (x : Rows n p) (θ y : Vec k) (t : ℝ) {I : Finset (Fin n)} {T H α : ℝ}
    (g : Geometry (centeredDesign J x) I B T (κ/8)) (tp : 0 < T)
    (th : energy θ ≤ (T/2)^2) (ts : |t| ≤ T/2)
    (hH : 1 ≤ H) (eh : energy θ ≤ k*H^2) (sh : |t| ≤ H)
    (ap : 1 ≤ α) (cap: RealCap ν P J x t H α) :
    ‖tangentCF ν (contour θ y) t J x - response (contour θ y) t (pop J P) J x‖ ≤
      exp (bil (pop J P) θ θ/2) * (2 * exp 1 * (49 * α^k * width (fitV k B H) (pop J P) J x) *
        ((1+energy y)^6 * fade c κ T y)) := by
  let W := width (fitV k B H) (pop J P) J x
  have wn : 0 ≤ W := width_nn ..
  have ak : 1 ≤ α ^ k := one_le_pow₀ ap
  have m1 : 1 ≤ 49 * α ^ k := by linarith
  have e1 : 1 ≤ exp 1 := Real.one_le_exp (by norm_num)
  have E := exp_nonneg (bil (pop J P) θ θ/2)
  have N : 0 ≤ fade c κ T y := exp_nonneg _
  have R : 1 ≤ (1+energy y)^6 := one_le_pow₀ (le_add_of_nonneg_right (e_non y))
  by_cases sm : W ≤ 1/16
  · refine (fit_relative data wgt bn kp cp gap J x θ y t g tp th ts hH eh sh sm).trans ?_
    gcongr
    exact le_mul_of_one_le_left wn m1
  have lg := le_of_not_ge sm
  have price := fit_large data wgt bn kp cp gap J x θ y t g tp th ts hH eh sh lg
  have fee : exp (-(exp (-4)*c)*(κ/8*min (T^2) (energy y))) ≤ fade c κ T y := by
    unfold fade decay
    exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right ..))
      (mul_nonneg (by positivity) (le_min (sq_nonneg _) (e_non y))))
  have at0 := cap θ eh
  have a0 := (mul_le_mul at0 fee (exp_nonneg _) ((norm_nonneg _).trans at0))
  refine price.trans ((add_le_add_right a0 _).trans ?_)
  have q : α^k ≤ (16 * α^k * W) * (1+energy y)^6 := by
    refine le_trans (b:=16*α^k*W) ?_ (le_mul_of_one_le_right (by positivity) R)
    linarith only [mul_le_mul_of_nonneg_left lg (zero_le_one.trans ak)]
  rw [mul_assoc (exp _), ←mul_add]
  refine mul_le_mul_of_nonneg_left ?_ E
  rw [←mul_assoc (33 * _) _ (fade ..), ←mul_assoc (2 * exp 1 * _) _ (fade ..), ←add_mul]
  refine mul_le_mul_of_nonneg_right ?_ N
  have q1 : 16*α^k*W+33*W≤2*exp 1*(49*α^k*W) := by
    have aw:=mul_le_mul_of_nonneg_right ak wn
    have a:=mul_le_mul_of_nonneg_right e1 (mul_nonneg (zero_le_one.trans ak) wn)
    linarith only [aw,wn,a]
  linarith only [q,mul_le_mul_of_nonneg_right q1 (zero_le_one.trans R)]

end OrdinaryWildThreeHalves.EvenFit
end
