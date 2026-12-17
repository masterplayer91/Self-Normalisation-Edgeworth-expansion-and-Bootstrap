import SelfNormalized.Section840ChooseCap
import SelfNormalized.Section840SignedOrthant
import SelfNormalized.Section840SignedPattern
import SelfNormalized.Section840GBand

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open TwoSided Motion Section811
open Calibration.Endpoints.Strip (projectedGap)
set_option maxHeartbeats 5500000
variable {m k n p : ℕ} {P : ProbabilityMeasure (Vec p)} {h : Vec p → ℝ}
variable {M κ U L b ρ s H r : ℝ}

/-- Remove the jitter without differentiating the fitted CDF. The lower and
upper comparisons are evaluated at their own shifted thresholds. The same
allowance is available for both, so there is no factor two from bracketing. -/
theorem endpoint_pair [NeZero k] [NeZero n] [NeZero p]
    (data : dataClass P M κ U) (sc : Score P h L)
    (J : Fin k ↪ Fin p) (A : Fin k → Vec p)
    (fac : ∀ j l,(∑ i,A j i*A l i) = pop J P j l)
    (kp0 : 0 < κ) (up : 0 < U) (ln : 0 ≤ L) (mn : 0 ≤ M)
    (cr : projectedGap P m b ρ) (bp : 0 < b) (rn : 0 ≤ ρ) (rho : ρ < 1)
    (g : OneBudget n p k m s H r L M κ U b ρ) {a x y : ℝ}
    (approx : ∀ t : ℝ, |t-s| ≤ step n p k L ρ →
      |tiltOrthant n P J A s h (jitterV n p k L ρ) (flatCut t) - a| ≤ x)
    (maj : ∀ t : ℝ, |t-s| ≤ step n p k L ρ →
      (fitStd p).real {z | ∀ j, t ≤ fitFactor A z j} ≤ 3*y) :
    |observed n P J h H (ceiling n p r) s - a| ≤
      24*(g.value*(rate n p)^2)*y + noiseCost k (jitterV n p k L ρ) (step n p k L ρ) + x := by
  let v := jitterV n p k L ρ
  let d := step n p k L ρ
  let T := ceiling n p r
  have dn : 0 ≤ d := sqrt_nonneg _
  have vp : v ≠ 0 := var_pos (zero_lt_one.trans_le (logSize_ge_one n p)) ln (slack_range rn rho).2
  obtain ⟨gn,price,_,_⟩ := g.control kp0 up ln mn rn rho
  have close (t : ℝ) (ht : |t-s| ≤ d) :
      |retainedPlus n P J h H T s v (flatCut t) - a| ≤ 24*(g.value*(rate n p)^2)*y + x := by
    have ty : |t| ≤ g.Y := by
      rw [← sub_add_cancel t s]
      exact (abs_add_le ..).trans (by linarith only [ht, show |s|+d ≤ g.Y from g.sz])
    have re := ref_eq data kp0 up J A fac t
    have rn' : 0 ≤ reference P J t := by rw [re]; exact measureReal_nonneg
    have ry : reference P J t ≤ 3*y := by rw [re]; exact maj t ht
    have e := one_orthant data sc J A fac (flatCut t) (fun _ => ty)
      (limits g.q J h) kp0 up ln mn g.en g.ku g.ru g.bc cr g.km bp rn rho
      g.ap g.au g.ak g.ac g.fit g.bulk
    refine (abs_sub_le _ _ _).trans (add_le_add (e.trans ?_) (approx t ht))
    have u := mul_le_mul_of_nonneg_left price (by norm_num : (0:ℝ) ≤ 8)
    exact (mul_le_mul u ry rn' (by positivity)).trans_eq (by ring)
  have lo : |s+d-s| ≤ d := by rw [add_sub_cancel_left,abs_of_nonneg dn]
  have hi : |s-d-s| ≤ d := by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg dn]
  have pair := one_bracket n P J sc.meas H T s vp dn
  change |observed n P J h H T s - a| ≤ 24*(g.value*(rate n p)^2)*y + noiseCost k v d + x
  exact abs_le.mpr ⟨by linarith only [pair.1,(abs_le.mp (close _ lo)).1],
    by linarith only [pair.2,(abs_le.mp (close _ hi)).2]⟩

#print axioms endpoint_pair
end OrdinaryWildThreeHalves.EvenFit.Signed
end
