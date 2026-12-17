import SelfNormalized.Section838FouSigned
open Real MeasureTheory Finset ProbabilityTheory Filter
open scoped NNReal ENNReal BigOperators Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One.Refit
open OrdinaryWildThreeHalves
open WildOrthantGeometry (orthant bil)
open Section811
set_option maxHeartbeats 3700000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c v:ℝ}
variable [NeZero p]
variable (P:ProbabilityMeasure (Vec p)) (F:Matrix (Fin p) (Fin p) ℝ)
variable (J:Fin k↪Fin p) (x:Rows n p) (t r α:ℝ)

/- The two elementary inequalities are adapted from the first variation
in Theorem43SingleEven and the product estimate in Section819OneLocal. -/
theorem second_order_shift (w u v:ℂ) {m:ℝ} (hw:‖Complex.exp w‖≤m)
    (hs:‖Complex.exp (w+(u-v))‖≤m) :
    ‖Complex.exp (w+(u-v))-Complex.exp w*(1+u)‖ ≤ m*(16*(‖u‖^2+‖v‖)) := by
  have mn:0≤m:=(norm_nonneg _).trans hw
  by_cases h:‖u‖^2+‖v‖≤1/4
  · have a:‖u‖≤1/2:=by nlinarith [norm_nonneg v]
    have b:‖v‖≤1/4:=by linarith [sq_nonneg ‖u‖]
    have sm:‖u-v‖≤1:=(norm_sub_le ..).trans (by linarith)
    have t:=Complex.norm_exp_sub_one_sub_id_le sm
    rw [Complex.exp_add,←mul_sub,norm_mul]
    apply mul_le_mul hw _ (norm_nonneg _) mn
    rw [show Complex.exp (u-v)-(1+u)=(Complex.exp (u-v)-1-(u-v))-v by ring]
    refine (norm_sub_le ..).trans ((add_le_add_right t _).trans ?_)
    have q:=pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le u v) 2
    nlinarith [norm_nonneg v,sq_nonneg (‖u‖-‖v‖)]
  · refine (norm_sub_le ..).trans ?_
    rw [norm_mul]
    have l:‖1+u‖≤1+‖u‖:=by simpa using norm_add_le (1:ℂ) u
    refine (add_le_add hs (mul_le_mul hw l (norm_nonneg _) mn)).trans ?_
    have c:1+(1+‖u‖)≤16*(‖u‖^2+‖v‖):=by nlinarith [sq_nonneg (‖u‖-1/2),norm_nonneg v]
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left c mn

theorem insert_skew {H F D:ℝ} {u a g s w:ℂ} (ha:‖a‖ ≤ H) (hg:‖g‖ ≤ H)
    (hw:‖w-a*(1+s)‖ ≤ H*F) (hs:‖s‖^2 ≤ F)
    (he:‖a-g*(1+u)‖ ≤ H*(16*D)) (hu:‖u‖^2 ≤ D) :
    ‖w-g*(1+u+s)‖ ≤ H*(4*(F+16*D)):=by
  have nn:0≤H:=(norm_nonneg _).trans ha
  have dp:0≤D:=(sq_nonneg _).trans hu
  have fp:0≤F:=(sq_nonneg _).trans hs
  have e:‖(a-g)*s‖ ≤ H*(2*F+17*D):=by
    rw [norm_mul]
    by_cases b:‖s‖≤1
    · have sub: ‖a-g‖≤H*(16*D)+H*‖u‖ :=by
        rw [show a-g = a-g*(1+u)+g*u by ring]
        refine (norm_add_le ..).trans ?_
        rw [norm_mul];exact add_le_add he (mul_le_mul_of_nonneg_right hg (norm_nonneg _))
      refine (mul_le_mul_of_nonneg_right sub (norm_nonneg s)).trans ?_
      rw [←mul_add,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ nn
      nlinarith only [b,dp,hu,hs,sq_nonneg (‖s‖-‖u‖),fp]
    · refine (mul_le_mul_of_nonneg_right ((norm_sub_le ..).trans (add_le_add ha hg))
        (norm_nonneg s)).trans ?_
      linarith only [mul_le_mul_of_nonneg_left
        (show 2*‖s‖ ≤ 2*F+17*D by nlinarith) nn]
  rw [show w-g*(1+u+s) = w-a*(1+s)+(a-g*(1+u))+(a-g)*s by ring]
  refine (norm_add_le ..).trans ((add_le_add_right (norm_add_le ..) _).trans ?_)
  linarith only [hw,he,e,mul_nonneg nn dp,mul_nonneg nn fp]

theorem fit_width_scale (R : Table k) (J : Fin k → Fin p) (x : Rows n p)
    {r : ℝ} (hr : 1 ≤ r) (V : ℝ) :
    width (V*r) R J x ≤ r^6 * width V R J x := by
  have h2 := pow_le_pow_right₀ hr (by decide : 2 ≤ 6)
  have h4 := pow_le_pow_right₀ hr (by decide : 4 ≤ 6)
  have h6 := one_le_pow₀ (n:=6) hr
  have a := Kn
  have b := total_nn (raw J x-R)
  have e := e_non (av J x)
  have f := block_nn J x
  have aux : fourthCoef k (V*r) ≤ r^6 * fourthCoef k V := by
    unfold fourthCoef
    linarith only [mul_le_mul_of_nonneg_left h4
      (show 0 ≤ K * V^4 * 16 * k by positivity)]
  unfold width
  rw [mul_add, mul_add (r^6)]
  apply add_le_add
  · apply add_le_add
    · rw [← mul_assoc, ←mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right aux (by positivity)) f
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [h6, mul_le_mul_of_nonneg_left h4 (show 0 ≤ V^4 by positivity)]) b
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [mul_le_mul_of_nonneg_left h2 (sq_nonneg V)]) e


end OrdinaryWildThreeHalves.EvenFit.One.Refit
