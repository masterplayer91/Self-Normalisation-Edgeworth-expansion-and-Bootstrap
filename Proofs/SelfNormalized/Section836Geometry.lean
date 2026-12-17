import SelfNormalized.Section836Frame
import SelfNormalized.Section836Row
open MeasureTheory Real Finset
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Endpoints
open OrdinaryWildThreeHalves.AdaptiveSieve
variable {n p k m : ℕ} {A B C D H K L M r s t δ κ η : ℝ}
set_option maxHeartbeats 2500000
open WildCountSupport.Specification (correl)
variable {P : ProbabilityMeasure (Fin p → ℝ)}
variable {x y : Rows n p}

theorem cov_scale {d e z : ℝ} (dp : 1 ≤ D) (kp : 0 < κ) (cn : 0 ≤ C)
    (dn : 0 ≤ d) (en : 0 ≤ e)
    (cap : 8*C ≤ κ^2*A)
    (a : A*(1+(k:ℝ))^10*d ≤ 1) (b : A*(1+(k:ℝ))^10*e ≤ 1)
    (h : D^2*z^2 ≤ C*(d+e)) :
    (1+(k:ℝ))*|z| ≤ κ/2 := by
  have p : z^2 ≤ C*(d+e) := (le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ dp)).trans h
  have l := mul_le_mul (pow_le_pow_right₀ (show (1:ℝ) ≤ 1+k by simp)
    (by decide : 2 ≤ 10)) p (sq_nonneg z) (by positivity)
  have v : (1+(k:ℝ))^10 * (8*C*(d+e)) ≤ κ^2*2 := by
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right cap (add_nonneg dn en)) (by positivity)).trans ?_
    rw [show (1+(k:ℝ))^10*(κ^2*A*(d+e)) =
      κ^2*(A*(1+(k:ℝ))^10*d + A*(1+(k:ℝ))^10*e) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith only [a,b]) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs]
  linarith only [l,v]

/-- At a passing block no row needs to be dropped in the conditional
Fourier comparison. This uses the original observations also for the refit. -/
theorem full_geometry [NeZero n] (law : dataClass P M κ K) (kp : 0 < κ) (bn : 0 ≤ B)
    (dn : 1 ≤ D) (cn : 0 ≤ C)
    (size : (1+2*B)^4*L^4*(16+256*B^4) ≤ A) (cap : 8*C ≤ κ^2*A)
    (fit : y=x ∨ ∃ w : Fin n → ℝ, (∀ i, |w i| ≤ B) ∧ y=draw x w)
    (cov : ∀ j l, D^2*(crossTotal (centered y) j l/n-correl P j l)^2 ≤
      C*(colRisk D x j + colRisk D x l))
    (J : Fin k ↪ Fin p)
    (ok : ∀ j, A*(1+(k:ℝ))^10*colRisk D x (J j) ≤ 1) :
    EvenFit.Geometry (centeredDesign J y) univ B (L*(1+k)*√D) (κ/8) := by
  have d0 := zero_lt_one.trans_le dn
  have nn (j) : 0 ≤ colRisk D x j := by unfold colRisk rowFourth;positivity
  constructor
  · intro v hv i _
    exact row_small (centeredDesign J y i) v bn (fun j =>
      small_coordinate dn (nn _) (scaled_fourth J i j fit d0.le) size (ok j)) hv
  exact frame_lower law J y kp (fun j l =>
    cov_scale dn kp cn (nn _) (nn _) cap (ok j) (ok l) (cov _ _))
#print axioms full_geometry
end OrdinaryWildThreeHalves.Calibration.Endpoints
