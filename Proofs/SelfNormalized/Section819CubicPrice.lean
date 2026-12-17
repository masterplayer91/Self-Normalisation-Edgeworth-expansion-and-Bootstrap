import SelfNormalized.Section819CubicUniform

/-! An unconditional estimate for skewness by the fourth-order width
and the excess of the design trace. No upper bound on that width enters. -/
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
set_option maxHeartbeats 2000000

variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}
open Section811


theorem skew_unconditional [NeZero n] (a:Fin k→ℂ) (t:ℝ) (R:Table k) (diag:∀j,R j j=1)
    (J:Fin k→Fin p) (x:Rows n p) {V:ℝ} (bound:tangentRadius a t≤V) :
    ‖skewSum a t J x‖ ≤ 2 + width V R J x := by
  let y := centeredDesign J x
  let z:=zRow a J x
  let d:=dRow a t J x
  let r:=fun i=>radius (z i) (d i)
  let T:=total (raw J x-R)
  let L:=1+V^2*(2*(k:ℝ))
  have tn:0≤T:=total_nn _
  have vn:0≤V:=(rad_pos a t).trans bound
  have lp:0<L:=by unfold L;positivity
  have rp(i):0≤r i:=rnon _ _
  have hl(i):r i ≤ V*size (y i):=
    (tangent_radius_bound a t (y i)).trans (mul_le_mul_of_nonneg_right bound (sqrt_nonneg _))
  have s (j:ℕ):(∑i,r i^j)≤V^j*(∑i,(size (y i))^j):=by
    rw [mul_sum]
    exact sum_le_sum fun i _=>(pow_le_pow_left₀ (rp i) (hl i) j).trans_eq (mul_pow ..)
  have trace : (∑i,size (y i)^2) ≤ (k:ℝ)*(2+T) := by
    refine (design_second J x).trans ?_
    have e(j): (∑i,x i (J j)^2)/(n:ℝ) ≤ 2+T := by
      have h := entry (raw J x - R) j j
      change |(raw J x - R) j j| ≤ √T at h
      simp only [Pi.sub_apply,diag,raw,←sq] at h
      nlinarith only [(abs_le.mp h).2,sq_sqrt tn,sq_nonneg (√T-1)]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun j _=>e j)
  have s₂: (∑i,r i^2)/L ≤ 2+T := by
    apply (div_le_iff₀ lp).mpr
    refine (s 2).trans ((mul_le_mul_of_nonneg_left trace (sq_nonneg _)).trans ?_)
    unfold L
    linarith only [tn,mul_nonneg (show 0≤V^2*k by positivity)
      (show 0≤2+T by positivity)]
  have s₄: L*(∑i,r i^4) ≤ fourthCoef k V/n*blockFourth J x := by
    have z₄: (∑i,r i^4)≤V^4*(16*k*blockFourth J x/n) :=
      (s 4).trans (mul_le_mul_of_nonneg_left (design_fourth J x) (by positivity))
    have hK : L ≤ K+K^2*(V^2*(2*k)) := by
      unfold L
      exact add_le_add (by linarith only [Kpos])
        (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith only [Kpos])))
    exact (mul_le_mul hK z₄ (sum_nonneg fun _ _=>by positivity)
      (lp.le.trans hK)).trans_eq (by unfold fourthCoef; ring)
  have young (i) : 2*r i^3 ≤ r i^2/L+L*r i^4 := by
    refine le_of_mul_le_mul_right ?_ lp
    rw [add_mul,div_mul_cancel₀ _ lp.ne']
    linarith only [sq_nonneg (r i-L*r i^2)]
  have h : ‖skewSum a t J x‖ ≤ (∑i,r i^2)/L + L*(∑i,r i^4) := by
    rw [sum_div,mul_sum,←sum_add_distrib]
    exact (norm_sum_le ..).trans (sum_le_sum fun i _ => (skew_le (z i) (d i)).trans (young i))
  refine h.trans ((add_le_add s₂ s₄).trans ?_)
  unfold width
  change _ ≤ 2 + (_ + (2+16*V^4)*T + _)
  linarith only [tn,mul_nonneg (show 0 ≤ V^4 by positivity) tn,
    mul_nonneg (sq_nonneg V) (e_non (av J x))]

end OrdinaryWildThreeHalves.EvenFit.One
end
