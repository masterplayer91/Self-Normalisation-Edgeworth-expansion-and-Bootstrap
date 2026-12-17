import PrepivotPhysicalTransfer
open MeasureTheory Set Real
open scoped BigOperators Matrix Classical
noncomputable section
namespace SelfNormalized.EmpiricalPrepivot
open Specification Experiments EmpiricalCube OrdinaryCLT

private theorem shift_once_for_local {η a A u s w:ℝ}(ep:0<η)(al:η≤a)(au:a≤1-η)(da:|A|≤u)(sw:|s|≤w)(su:u≤η/16)(ww:w≤η/16):a-A+s∈Icc (η/2) (1-η/2):=by
  exact ⟨by linarith only [ep,al,(abs_le.mp da).2,(abs_le.mp sw).1,su,ww],by linarith only [ep,au,(abs_le.mp da).1,(abs_le.mp sw).2,su,ww]⟩

private theorem away_intercept {a t u w e F At Aa:ℝ}(up:0≤u)(step:|t-a|≤u+w)
    (lip:|At-Aa|≤u*|t-a|)(reg:|F-(t+At)|≤e)(err:e+u^2+u*w<w):
    |F-(t+Aa)|<w:=by
  have step':=lip.trans (mul_le_mul_of_nonneg_left step up)
  rw [show F-(t+Aa)=F-(t+At)+(At-Aa) by ring]
  apply (abs_add_le ..).trans_lt
  apply (add_le_add reg step').trans_lt
  linarith only [err,mul_add u u w,pow_two u]

/-- The original inclusive rank (including all ties) is bracketed by the
same fitted physical events, with the second rank correction set to zero.
This is the expansion needed under each actual empirical parent. -/
theorem first_physical_brackets {n p:ℕ}[NeZero p][NeZero n](x:Rows n p)(D:ℝ→ℝ)
    {η a C J:ℝ}(ep:0<η)(ac:a∈Icc η (1-η))(cp:0≤C)(jp:0<J)
    (small:C*sqrt J≤min (1/8) (η/16) ∧ C*J≤η/16 ∧ sixthRankWidth C*J≤η/16)
    (diag:∀j,(sampleFactor x*(sampleFactor x).transpose) j j=1)
    (ch:ScaledRankChart D η (C*sqrt J))
    (raw:∀t∈Icc (η/2) (1-η/2),|fittedCubeCDF x (radiusCDF (sampleFactor x)) t-(t+D t)|≤C*J):
    let q:=factorRadius (sampleFactor x)
    let w:=sixthRankWidth C*J
    (maximum .absolute x≤q (a-D a-w) → empiricalRank x<a) ∧
    (empiricalRank x≤a → maximum .absolute x<q (a-D a+w)):=by
  intro q w
  let u:=C*sqrt J
  let f:=fittedCubeCDF x (radiusCDF (sampleFactor x))
  let H:=radiusCDF (sampleFactor x) (maximum .absolute x)
  have cm:=fittedCubeCDF_mono x (radiusCDF (sampleFactor x))
  have ee:f H=empiricalRank x:=fittedCubeCDF_at_observed _ _ (radius_coordinate_strict (sampleFactor x) diag)
  have up:0≤u:=mul_nonneg cp (sqrt_nonneg _)
  have wp:0<w:=by dsimp only [w,sixthRankWidth];positivity
  have us:u≤1/8:=small.1.trans (min_le_left ..)
  have ut:u≤η/16:=small.1.trans (min_le_right ..)
  have wt:w≤η/16:=small.2.2
  have a0:η≤a:=ac.1;have a1:a≤1-η:=ac.2
  have ai:a∈Icc (η/2) (1-η/2):=⟨by linarith only [a0,ep],by linarith only [a1,ep]⟩
  have da:|D a|≤u:=ch.size a ai
  have usq:u^2=C^2*J:=by dsimp only [u];rw [mul_pow,sq_sqrt jp.le]
  have uw:=mul_le_mul_of_nonneg_right us wp.le
  have err:C*J+u^2+u*w<w:=by
    rw [usq];dsimp only [w,sixthRankWidth] at *
    nlinarith only [uw,jp,mul_nonneg cp jp.le,mul_nonneg (sq_nonneg C) jp.le]
  have near (s:ℝ)(sp:|s|≤w):
      let t:=a-D a+s
      t∈Icc (η/2) (1-η/2) ∧ |f t-(t+D a)|<w:=by
    intro t
    have d:|t-a|≤u+w:=by
      rw [show t-a=s-D a by dsimp only [t];ring]
      exact (abs_sub ..).trans ((add_le_add sp da).trans_eq (add_comm ..))
    have int:t∈Icc (η/2) (1-η/2):=by
      have it:=shift_once_for_local ep a0 a1 da sp ut wt
      exact it
    refine ⟨int,away_intercept up d (ch.variation t int a ai) (raw t int) err⟩
  have hm:=near (-w) (by simp [abs_of_pos wp]);have hp:=near w (by simp [abs_of_pos wp])
  have r₁:=radius_coordinate_order (sampleFactor x) diag x (half_pos ep) ((half_pos ep).trans_le hm.1.1) hm.1.2
  have r₂:=radius_coordinate_order (sampleFactor x) diag x (half_pos ep) ((half_pos ep).trans_le hp.1.1) hp.1.2
  constructor
  · intro mx
    have rr:f H≤f (a-D a+ -w):=cm (r₁.1.mpr (by simpa only [sub_eq_add_neg] using mx))
    have bd:f (a-D a+ -w)-(a-D a+ -w+D a)<w:=(abs_lt.mp hm.2).2
    rw [←ee];linarith only [rr,bd]
  · intro rk
    apply r₂.2.mp
    by_contra! big
    have rr:f (a-D a+w)≤f H:=cm big
    have bd: -w<f (a-D a+w)-(a-D a+w+D a):=(abs_lt.mp hp.2).1
    rw [←ee] at rk;linarith only [rk,rr,bd]

end SelfNormalized.EmpiricalPrepivot
#print axioms SelfNormalized.EmpiricalPrepivot.first_physical_brackets
