import SelfNormalized.Section818LargeWindow
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
theorem up_width (P:ProbabilityMeasure (Vec p)) (A:Matrix (Fin p) (Fin p) ℝ)
    (s V:ℝ) (x:Rows n p) {u z:ℝ} (zn:0≤z) (u1:1≤u):
    u*allWidth n P A s z V x ≤ allWidth n P A s (u*z) V x:=by
  unfold allWidth;rw [mul_sum]
  apply sum_le_sum
  intro J _
  by_cases j:J=∅
  · subst J
    have h (B:ℝ) (R:Table 0) (L:Fin 0→Fin p): width B R L x=0:=by
      simp [width,total,blockFourth,energy]
    simp only [h,mul_zero,le_refl]
  · rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (width_nn ..)
    rw [weight,weight,←avg_mul]
    apply avg_le;intro o
    rw [←mul_assoc,show 2*(u*z)=u*(2*z) by ring,mul_pow u (2*z)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_self_pow₀ u1 (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr j))) (by positivity)) measureReal_nonneg

end OrdinaryWildThreeHalves.EvenFit
end
