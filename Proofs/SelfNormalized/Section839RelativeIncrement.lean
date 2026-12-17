import SelfNormalized.Section838Layers
import SelfNormalized.Section838Slope

/-! A one-sided Gaussian joint increment estimate at every threshold in
a logarithmic window. Translating the shell and using the tangent bound
for the exponential only requires a first Hermite moment and dual energy. -/

open Real MeasureTheory ProbabilityTheory Finset Filter
open scoped BigOperators NNReal ENNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints.Response
open OrdinaryWildThreeHalves (coreIndex)
open OrdinaryWildThreeHalves.AdaptiveSieve
open WildCountSupport.Specification (correl)
open EvenFit EvenFit.One
open Section811
set_option maxHeartbeats 3500000
variable {k p : ℕ} {M κ t s q b K μ d : ℝ}
variable {P : ProbabilityMeasure (Fin p → ℝ)} {F : Matrix (Fin p) (Fin p) ℝ}
variable {V : Fin k → Vec p} {E : Set (Vec p)}

def incrementCost (κ : ℝ) := 38 * (1 + 1/κ)

theorem incrementCost_pos (kp : 0 < κ) : 0 < incrementCost κ := by
  unfold incrementCost
  positivity

private theorem dual_mean (h : Window V E κ q s b μ) :
    |∫w in E, fitLinear (dualSum V) w ∂fitStd p| ≤ k*(37*b*μ) := by
  have f : fitLinear (dualSum V) = fun w => ∑i,fitLinear (V i) w := by
    funext w
    simp only [fitLinear,dualSum,sum_mul]
    exact sum_comm
  rw [f,integral_finset_sum _ fun i _ => lin_int (V i) E]
  exact sum_uniform h.lin

private theorem tangent_loss (h : Window V E κ q s b μ) (dn : 0 ≤ d) (ds : d ≤ 1) :
    (fitStd p).real E - (∫w in E,likelihoodAt (dualSum V) (-d) w ∂fitStd p) ≤
      d*(k*(37*b*μ) + (k:ℝ)^2*(1/κ)*μ) := by
  let v := dualSum V
  let e := OrdinaryWildThreeHalves.energy v
  have en : 0 ≤ e := e_non v
  have eb : e ≤ (k:ℝ)^2*(1/κ) := dualSum_energy V h.en
  have ii : IntegrableOn (fun _ : Vec p => (1:ℝ)) E (fitStd p) := integrable_const _
  have ic : IntegrableOn (fun _ : Vec p => e) E (fitStd p) := integrable_const _
  have il : IntegrableOn (likelihoodAt v (-d)) E (fitStd p) :=
    (mask_mgf v (-d) ((-d)^2*e/2)).1.integrableOn
  have step (w : Vec p) : 1 - likelihoodAt v (-d) w ≤ d*(fitLinear v w + e) := by
    change 1-exp (-d*fitLinear v w-(-d)^2*e/2) ≤ _
    have a := add_one_le_exp (-d*fitLinear v w-(-d)^2*e/2)
    have m := mul_le_mul_of_nonneg_right (show d^2 ≤ d by nlinarith) en
    linarith only [a,m,mul_nonneg dn en]
  have bound := integral_mono (μ:=(fitStd p).restrict E) (ii.sub il)
    (((lin_int v E).add ic).const_mul d) step
  erw [integral_sub ii il,integral_const_mul,integral_add (lin_int v E) ic,
       setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,mul_one] at bound
  apply bound.trans
  apply mul_le_mul_of_nonneg_left _ dn
  apply add_le_add ((le_abs_self _).trans (dual_mean h))
  rw [mul_comm]
  exact mul_le_mul eb h.hm measureReal_nonneg (en.trans eb)

private theorem increment_price (kp : 0 < κ) (hq : 1 ≤ q) (dn : 0 ≤ d) (mn : 0 ≤ μ)
    (k : ℕ) :
    d*(k*(37*cap κ q k*μ) + (k:ℝ)^2*(1/κ)*μ) ≤
      d*q*incrementCost κ*(weight^k*μ) := by
  have qn := zero_le_one.trans hq
  have kn : (k:ℝ) ≤ 1+k := by linarith
  have kp' : 0 ≤ 1/κ := by positivity
  have kr : 1/κ ≤ q*(1+1/κ) :=
    (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_left (by positivity) hq)
  have cn : 0 ≤ cap κ q k := by unfold cap; positivity
  calc
    _ ≤ d*((1+k)*(37*cap κ q k*μ) + (1+(k:ℝ))^2*(q*(1+1/κ))*μ) := by gcongr
    _ = d*q*incrementCost κ*((1+(k:ℝ))^2*μ) := by unfold incrementCost cap; ring
    _ ≤ _ := by
      have cp := incrementCost_pos kp
      have pw := pay_poly k 2 (by decide)
      gcongr

/-- The upper joint mass lost when moving the threshold from s to t.
Only s is required to lie in the window. -/
theorem joint_increment [NeZero p] (law : dataClass P M κ K) (kp : 0 < κ) (up : 0 < K)
    (fac : ∀ i j, (∑ a,F i a*F j a) = correl P i j) (hq : 1 ≤ q)
    (sq : |s| ≤ q) (lg : log p ≤ q^2) (st : s ≤ t) (J : Finset (Fin p)) :
    upperIntersection F J s - upperIntersection F J t ≤
      (t-s)*q*incrementCost κ*cover (padded F s) weight J := by
  let A := fun i => F (coreIndex J i)
  let V := fitDual P (coreIndex J) A
  have w := window law kp up fac hq sq lg J
  have m (u : ℝ) : (fitStd p).real (shellEvent A u) = upperIntersection F J u :=
    base_mass law kp up fac J u
  rw [←m s,←m t]
  unfold cover
  have dn := sub_nonneg.mpr st
  by_cases large : 1 ≤ (t-s)*q
  · have pw : 1 ≤ weight^J.card := by simpa using pay_poly J.card 0 (by decide)
    have cost : 1 ≤ incrementCost κ := by
      unfold incrementCost
      linarith only [show 0 ≤ 1/κ by positivity]
    have pad := le_mul_of_one_le_left w.hp.le pw
    exact (sub_le_self _ measureReal_nonneg).trans (w.hm.trans (pad.trans
      (le_mul_of_one_le_left (w.hp.le.trans pad) (one_le_mul_of_one_le_of_one_le large cost))))
  have ds : t-s ≤ 1 :=
    (le_mul_of_one_le_right dn hq).trans (le_of_not_ge large)
  let R := blockPopulation P (coreIndex J)
  have unit : IsUnit R.det :=
    isUnit_iff_ne_zero.mpr (block_positive P law kp (ordered J)).det_pos.ne'
  have hd : ∀i j,(∑l,V i l*A j l)=if i=j then 1 else 0 :=
    fit_dual A R R⁻¹ (fun _ _ => fac _ _) (Matrix.nonsing_inv_mul R unit)
  rw [radial A V hd s t,show s-t = -(t-s) by ring]
  exact (tangent_loss w dn ds).trans (increment_price kp hq dn w.hp.le J.card)

#print axioms joint_increment
end OrdinaryWildThreeHalves.Calibration.Endpoints.Response
