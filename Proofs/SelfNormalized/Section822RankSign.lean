import SelfNormalized.Section822RankWindow

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 2400000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q r η:ℝ}
open WildCountSupport.RectangleSieve WildCountSupport.PopulationAssembly
open SelfNormalized.GaussianOrthant (orthant)
open WildOrthantGeometry (gaussianOrthantMass gaussianMass_pos_one)
variable {P:ProbabilityMeasure (Vec p)} {A:Matrix (Fin p) (Fin p) ℝ}



/-- Interpolation for sign decisions. A *local* inverse bound suffices.
Only squared errors survive in the enlargement of the decision interval. -/
theorem sign_interpolation {d g K u y z:ℝ} (dp:0<d) (du:d≤1)
    (gp:0≤g) (kn:0≤K) (loc:|u|≤d → |y-z| ≤ K*g*|u|):
    |y-z| ≤ |z|/2+(K^2*g^2+(z-u)^2+1/d*((y-z)^2+(z-u)^2)):=by
  have a:0≤K^2*g^2:=by positivity
  have b:0≤1/d*((y-z)^2+(z-u)^2):=by positivity
  have c:|y-z|≤d/4+1/d*(y-z)^2:=by
    rw [one_div,inv_mul_eq_div,←sub_le_iff_le_add',le_div_iff₀ dp]
    nlinarith only [sq_nonneg (|y-z|-d/2),sq_abs (y-z)]
  rw [mul_add] at b ⊢
  have e:0≤1/d*(z-u)^2:=by positivity
  by_cases s:d≤2*|z|
  · linarith only [s,a,c,e,sq_nonneg (z-u)]
  by_cases h:d≤2*|z-u|
  · have f:d/4≤1/d*(z-u)^2:=by
      rw [one_div,inv_mul_eq_div,le_div_iff₀ dp]
      nlinarith only [pow_le_pow_left₀ dp.le h 2,sq_abs (z-u)]
    linarith only [f,abs_nonneg z,a,c,sq_nonneg (z-u)]
  have r:|u|≤|z|+|z-u|:=by simpa [abs_sub_comm u z,add_comm] using abs_sub_le u z 0
  have l:=(loc (by linarith)).trans (mul_le_mul_of_nonneg_left r (mul_nonneg kn gp))
  have sq:|z|^2≤|z|:=by nlinarith only [s,du,abs_nonneg z]
  nlinarith only [sq,l,b,sq_nonneg (K*g-|z|),sq_nonneg (K*g-|z-u|),
    sq_abs (z-u),sq_nonneg (z-u)]

theorem inverse_pair (up:0<U) (ep:0<η) (eu:η<1/2):
    ∃K:ℝ,0<K ∧ ∀ (p:ℕ) [NeZero p] (P:ProbabilityMeasure (Vec p))
      (A:Matrix (Fin p) (Fin p) ℝ) {M κ:ℝ} (_data:dataClass P M κ U)
      (_fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
      {t q:ℝ}, gaussianMaxCDF A t∈Icc η (1-η) →
      |gaussianMaxCDF A q-gaussianMaxCDF A t|≤η/2 →
      |q-t|≤K*|gaussianMaxCDF A q-gaussianMaxCDF A t|:=by
  obtain ⟨K,kp,inv⟩:=WildWinnerShift.gaussian_inverse_central up (half_pos ep) (by linarith)
  refine ⟨K,kp,?_⟩
  intro p _ P A M κ data fac t q mid sm
  have u:=abs_le.mp sm
  have a:=one_le_sqrt.mpr (le_add_of_nonneg_right (Real.log_natCast_nonneg p))
  rcases le_total t q with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    refine (le_mul_of_one_le_left (sub_nonneg.mpr h) a).trans ?_
    exact (inv p P A data fac h (by linarith only [mid.1,ep])
      (by linarith only [mid.2,u.2])).trans (mul_le_mul_of_nonneg_left (le_abs_self _) kp.le)
  · rw [abs_sub_comm,abs_sub_comm (gaussianMaxCDF A q),abs_of_nonneg (sub_nonneg.mpr h)]
    refine (le_mul_of_one_le_left (sub_nonneg.mpr h) a).trans ?_
    exact (inv p P A data fac h (by linarith only [mid.1,u.1])
      (by linarith only [mid.2,ep])).trans (mul_le_mul_of_nonneg_left (le_abs_self _) kp.le)

end OrdinaryWildThreeHalves.EvenFit.One
