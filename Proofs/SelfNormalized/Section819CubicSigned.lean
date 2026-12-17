import SelfNormalized.Section819CubicHermite

/-! Removing the smoothing noise under the one-sided signed Gaussian law. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811

open SelfNormalized.GaussianOrthant (orthant gaussianOrthantMass)

def signedOrthant (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p) (J : Fin k → Fin p)
    (x : Rows n p) (t : ℝ) (v : ℝ≥0) (q : Vec k) :=
  ∫ y in orthant q, smDens (fitStd p)
    (fitSigned (fitDual P J A) (raw J x - pop J P) t J x) (fitFactor A) v y

def signedRawOrthant (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) (q : Vec k) :=
  ∫ w in fitFactor A ⁻¹' orthant q, fitSigned (fitDual P J A) (raw J x - pop J P) t J x w ∂fitStd p

def fitSignedNorm (P : ProbabilityMeasure (Vec p)) (A : Fin k → Vec p)
    (J : Fin k → Fin p) (x : Rows n p) (t : ℝ) :=
  √(∫ w, fitSigned (fitDual P J A) (raw J x - pop J P) t J x w ^ 2 ∂fitStd p)

theorem fit_signed_desmooth {P : ProbabilityMeasure (Vec p)} (data : dataClass P M κ U)
    (A : Fin k → Vec p) (J : Fin k → Fin p) (fac : ∀ j l,(∑ i,A j i*A l i) = pop J P j l)
    (x : Rows n p) (t : ℝ) (q : Vec k) {d : ℝ} (dp : 0 < d) {v : ℝ≥0} (hv : v ≠ 0) :
    |signedRawOrthant P A J x t q - signedOrthant P A J x t v q| ≤
      fitSignedNorm P A J x t * (√(k*(2*d/√(2*π))) + k*(v/d^2)) := by
  let D := fitDual P J A
  let Δ := raw J x - pop J P
  have sc := noise_removal (fitStd p) _ (fit_signed D Δ t J x).meas (fit_signed_mem D Δ t J x)
    (fitFactor A) (by unfold fitFactor;fun_prop) hv q dp
  refine sc.trans (mul_le_mul_of_nonneg_left (add_le_add_right (sqrt_le_sqrt ?_) _)
    (sqrt_nonneg _))
  have b (j : Fin k) : (fitStd p).real {x | |fitFactor A x j - q j| ≤ d} ≤
      2*d/√(2*π) := by
    have hm : Measurable (fun w => fitFactor A w j) := by unfold fitFactor; fun_prop
    have hs : MeasurableSet {y : ℝ | |y - q j| ≤ d} :=
      measurableSet_le (((measurable_id.sub_const _).abs)) measurable_const
    have e := map_measureReal_apply hm hs (μ := fitStd p)
    rw [fit_standard_law A _ (pop_diag data J) fac] at e
    have m := gauss_strip_v (show (1:ℝ≥0) ≠ 0 by norm_num) (q j) dp.le
    rw [e] at m
    simpa using m
  simpa using sum_le_sum (s:=univ) (fun j _ => b j)

end OrdinaryWildThreeHalves.EvenFit.One
end
