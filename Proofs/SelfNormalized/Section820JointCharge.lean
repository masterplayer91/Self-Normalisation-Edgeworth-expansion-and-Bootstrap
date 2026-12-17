import SelfNormalized.Section820Join
import SelfNormalized.Section820OneDelete
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2000000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t D Q L H η β u γ:ℝ}
open SelfNormalized.WildCube (Parameters Data curve wildCDF reference_level curve_mono wildCDF_mono fitted signedError relaxed crossing)
open SelfNormalized.Experiments (maximum maximum_le_iff)
open SelfNormalized.EmpiricalCube (factorRadius)
open SelfNormalized.Specification (momentBound ell)

open Section811.Bridge

/-- The joint cost of a full re-fit. The proof-only intersection affects just
the coefficients. The CDF on the left uses the original, unscreened refit. -/
theorem joint_charge [NeZero n] [NeZero p]
    {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}
    {M₁ b₀ b R S C K s:ℝ} (bp:0<b) (sp:0<S) (cp:0<C) (kp:0<K)
    (bad:((sample P n).prod (sample ν n)).real
      {z|¬regular M₁ (κ/4) B b R Q P (bandProxy b₀ b z.1 z.2)}≤S*(logSize n p^3/n))
    (drop:Charge ((sample P n).prod (sample ν n)) (refitDrop ν b₀ b s) (C*(logSize n p^3/n)^2))
    {W:Rows n p×Vec n→ℝ} (cost:Charge ((sample P n).prod (sample ν n)) W (K*(logSize n p^3/n)))
    (main:∀x w, let y:=bandProxy b₀ b x w
          regular M₁ (κ/4) B b R Q P y →
          ∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
          2*(((1/(κ/4))/(κ/4))*t^2+1) ≤ (L*√(logSize n p))^2 →
          |leftFit ν (screen b y) t-clippedFormula P A b y t| ≤ W (x,w)):
    ∃V:Rows n p×Vec n→ℝ, Charge ((sample P n).prod (sample ν n)) V ((2*(S+K)+(C+1))*(logSize n p^3/n)) ∧
    ∀x w,∀t:ℝ,0<t → s≤t → 1≤L*√(logSize n p) → |t|≤L*√(logSize n p) →
          2*(((1/(κ/4))/(κ/4))*t^2+1) ≤ (L*√(logSize n p))^2 →
          |leftFit ν (resample x w) t-clippedFormula P A b (bandProxy b₀ b x w) t| ≤ V (x,w):=by
  let r:=logSize n p^3/n
  have rn:0≤r:=by unfold r;rw [←rate_squared]; positivity
  obtain ⟨T,tc,dom,cover⟩:=charge_join sp kp rn bad cost
  have d:Charge ((sample P n).prod (sample ν n)) (refitDrop ν b₀ b s) ((C+1)*r):=by
    refine ⟨drop.meas,drop.nn,drop.int,?_⟩
    by_cases small:r≤1
    · exact drop.est.trans (mul_le_mul (by linarith) (by nlinarith : r^2≤r) (sq_nonneg _) (by positivity))
    · refine le_trans (integral_mono drop.int (integrable_const (1:ℝ)) (fun _=>measureReal_le_one)) ?_
      simpa using one_le_mul_of_one_le_of_one_le (by linarith:1≤C+1) (le_of_not_ge small)
  refine ⟨fun z=>T z+refitDrop ν b₀ b s z,by rw [add_mul];exact tc.add d,?_⟩
  intro x w t tp st hH sh eH
  by_cases h:regular M₁ (κ/4) B b R Q P (bandProxy b₀ b x w)
  · dsimp only
    rw [add_comm]
    exact (abs_sub_le _ _ _).trans (add_le_add (refit_restore ν b₀ x w bp.le tp st)
      ((main x w h t tp st hH sh eH).trans (dom _)))
  · have c₀:=clamp_range P A b (bandProxy b₀ b x w) t
    have f:leftFit ν (resample x w) t∈Icc (0:ℝ) 1:=⟨measureReal_nonneg,measureReal_le_one⟩
    refine le_trans ?_ ((cover (x,w) h).trans (le_add_of_nonneg_right (drop.nn _)))
    exact abs_le.mpr ⟨by linarith only [c₀.2,f.1],by linarith only [c₀.1,f.2]⟩

end OrdinaryWildThreeHalves.EvenFit.One
