import SelfNormalized.Section819OneAggregate
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open SelfNormalized.WildCube (Parameters Data curve)
open Section811.Bridge

/-- Bounding a one-sided intersection by its absolute-value counterpart.
This does not cost any power of the ambient dimension. -/
theorem weight_upper {z s:ℝ} (zn:0≤z) (sn:0≤s)
    (A:Matrix (Fin p) (Fin p) ℝ) (J:Finset (Fin p)):
    z^J.card * upperIntersection A J s ≤ weight A s z J:=by
  letI : IsProbabilityMeasure (standardArray p) := Measure.pi.instIsProbabilityMeasure _
  let Y:=correlatedObservation A
  have ym(j):Measurable (fun w=>Y w j):=by unfold Y correlatedObservation;fun_prop
  have a:upperIntersection A J s ≤ (standardArray p).real (exceed (modulus Y) J s):=
    measureReal_mono (fun w hw j hj=>(hw j hj).trans_le (le_abs_self _))
  refine (mul_le_mul_of_nonneg_left a (by positivity)).trans_eq ?_
  rw [all_signs _ _ ym J sn,←avg_mul, weight]
  congr 1
  funext o
  have gs:reflect o ∘ Y=correlatedObservation (factor o A):=funext fun g=>(obs_eq o A g).symm
  rw [gs,mul_pow,upperIntersection];ring

theorem prob_le (ν:ProbabilityMeasure ℝ) (S:Set (ℝ×Vec n)):
    (fitProb ν n).real S ≤ 2*(EvenFit.fitProb ν n).real S :=by
  rw [fitProb,EvenFit.fitProb,fitPair,Measure.real,Measure.real,Measure.smul_apply,
    Measure.add_apply,smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)]
  linarith only [ENNReal.toReal_nonneg (a:=(fitSignLaw ν n (-1)) S)]

theorem last_level (ν:ProbabilityMeasure ℝ) (b:ℝ) (x:Rows n p) {t:ℝ} (tp:0<t) (m:ℕ):
    level (tangentWeights ν b x t) m ≤ 2*level (EvenFit.tangentWeights ν b x t) m:=by
  rw [level,level,mul_sum]
  apply sum_le_sum
  intro J _
  unfold tangentWeights EvenFit.tangentWeights modulus
  rw [mask_atoms _ _ _ (marked_meas x t),mask_atoms _ _ _ (fun j=>(marked_meas x t j).abs)]
  unfold maskMass
  split_ifs with h
  · refine (measureReal_mono (μ:=fitProb ν n) ?_).trans (prob_le ν _)
    intro w hw j hj
    exact (hw j hj).trans_le (le_abs_self _)
  · simp

theorem tangent_bound [NeZero n] [NeZero p] {P : ProbabilityMeasure (Vec p)}
    (data : dataClass P M κ U) (wgt : weightClass ν B) (bn : 0 ≤ B) (kp : 0 < κ)
    (up : 0 < U) (cp : 0 < c) (gap : ScalarGap ν c)
    (A : Matrix (Fin p) (Fin p) ℝ)
    (fac : ∀ i j,(∑ l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (x : Rows n p) {s t b C L m : ℝ} (ap : 0 < C) (m1 : 20 ≤ m)
    (good : x ∉ originalLinearBandBad M κ B b C 0)
    (ru : rate n p ≤ 1)
    (small₁ : (26*m)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ fitDecay c κ)
    (small₂ : (4*L^2)*4*(retFreqScale C B)^2 * uniformOrderConstant * rate n p ≤ 1)
    (st: |min s t-s| *(1+|s|)≤1) (hH : 1 ≤ L*√(logSize n p)) (sh : |t| ≤ L*√(logSize n p))
    (eH : 2 * (((1/κ)/κ) * t^2 + 1) ≤ (L*√(logSize n p))^2)
    {α η :ℝ} (a1:1≤α) (rc:AllCaps ν P b t L α x)
    (ep:0<η) (central:curve A s∈Icc η (1-η)) (tp:0<t):
    |tangentCDF ν b x t-affineCDF P A b x t| ≤ 2*largeFull ν P A b t x+
      2*((sumBudget U η (boundZ L (fitDecay c κ) κ U α * exp (fitShift κ U) * exp 1) +
      fitNoiseConst (fitDecay c κ) κ * exp 1) * rate n p ^ 2) := by
  have rp:0<rate n p:=by
    have en:=zero_lt_one.trans_le (logSize_ge_one n p)
    have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
    rw [rate_sqrt_form];positivity
  refine (tangent_error ν P A b x tp (order_drop rp ru).1).trans (add_le_add le_rfl ?_)
  exact (last_level ν b x tp _).trans (mul_le_mul_of_nonneg_left
    (end_level data wgt bn kp up cp gap A fac x ap m1 good ru small₁ small₂ st hH sh eH a1 rc ep central tp)
      (by norm_num))

end OrdinaryWildThreeHalves.EvenFit.One
