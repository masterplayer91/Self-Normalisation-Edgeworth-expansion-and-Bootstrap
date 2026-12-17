import SelfNormalized.Section827JoinEstimate
open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal
noncomputable section
namespace SelfNormalized.TwoRunBounds
open SelfNormalized.Experiments SelfNormalized.TwoRunLaws
set_option maxHeartbeats 1200000
variable {n p m k : ℕ} {a H : ℝ}

open SelfNormalized.Specification (momentBound standardRows correl spectralBounds liftGap)
open SelfNormalized.WildWeights SelfNormalized.Cramer
variable [NeZero p] {M κ U b ρ η D B C c K T:ℝ}
variable {w:NumSpace p→ℂ} {χ:ScatterSpace p→ℝ}

variable {x:Rows n p} {V L:ℝ}

namespace Pop
variable {P:RowLaw p} {s t J:ℝ} {d₀:Rows n p}

theorem CoupledDesign.variation [NeZero n] (g:CoupledDesign w χ η c K H B U C V T d₀ x)
    (ep:0<η) (kn:0≤K) (cp:0<c) (vn:0≤V) (tn:0≤T)
    (hs:s∈Icc η (1-η)) (ht:t∈Icc η (1-η)):
    |commonBias w χ d₀ s x-commonBias w χ d₀ t x|-(s-t)^2≤
      (2*(T+16*p)+jetSlope p K c V^2)*sixthWidth x:=by
  have v:=g.lip.move g.design kn cp vn (r:=1) (by norm_num)
    (jet_in_area ep hs) (jet_in_area ep ht)
  have d:‖(s,(0:ℝ))-(t,(0:ℝ))‖=|s-t|:=by simp [Prod.norm_def]
  rw [d] at v
  have y:|rankJet w χ x s 1-rankJet w χ x t 1|≤jetSlope p K c V*√(sixthWidth x)*|s-t|:=v
  have h:1/(n:ℝ)^2≤sixthWidth x:=by unfold sixthWidth;exact le_add_of_nonneg_right (by positivity)
  have small:(T+16*p)/(n:ℝ)^2 ≤ (T+16*p)*sixthWidth x:=by
    simpa only [←mul_div_assoc,mul_one] using
      mul_le_mul_of_nonneg_left h (by positivity:0≤T+16*p)
  have l:=(g.near _ hs).trans small
  have r:=(g.near _ ht).trans small
  rw [abs_sub_comm] at r
  have m:=(abs_sub_le _ (rankJet w χ x s 1) _).trans
    (add_le_add l ((abs_sub_le _ (rankJet w χ x t 1) _).trans (add_le_add y r)))
  let A:=jetSlope p K c V
  have u:=sq_nonneg (A*√(sixthWidth x)-|s-t|)
  rw [sub_sq,mul_pow,Real.sq_sqrt (sixthWidth_pos x).le,sq_abs] at u
  unfold A at u
  linarith only [m,u,sq_nonneg (s-t),mul_nonneg (sq_nonneg (jetSlope p K c V)) (sixthWidth_pos x).le]

theorem variation_price [NeZero n] {F N:ℝ} {h:ℝ→Rows n p→ℝ} {S:Set (Rows n p)}
    (hm:momentBound P 6 M) (jp:0<J) (fp:0<F)
    (si:Integrable (h s) (sample P n)) (ti:Integrable (h t) (sample P n))
    (sb:∀x,|h s x|≤J) (tb:∀x,|h t x|≤J)
    (se:|cdf P n s-s-(∫x,h s x ∂sample P n)|≤N/(n:ℝ)^2)
    (te:|cdf P n t-t-(∫x,h t x ∂sample P n)|≤N/(n:ℝ)^2)
    (bad:(sample P n).real S≤L/(n:ℝ)^2)
    (localBd:∀x∉S, |h s x-h t x|-(s-t)^2≤F*sixthWidth x):
    |(cdf P n s-s)-(cdf P n t-t)|≤(2*N+F*|1+p*M|+2*J*L)/(n:ℝ)^2+(s-t)^2:=by
  obtain ⟨wi,we⟩:=sixthWidth_mean (n:=n) P M hm
  have u:=we.trans (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have di:Integrable (fun x=>h s x-h t x) (sample P n):=si.sub ti
  have i:Integrable (fun x=>|h s x-h t x|-(s-t)^2) (sample P n):=di.abs.sub (integrable_const _)
  have bd:∀x,|h s x-h t x|-(s-t)^2≤2*J:=by
    intro x
    exact (sub_le_self _ (sq_nonneg _)).trans ((abs_sub ..).trans
      ((add_le_add (sb x) (tb x)).trans_eq (two_mul J).symm))
  have g:=exceptional_integral i wi (fun x=>(sixthWidth_pos x).le) fp.le
    (by positivity:0≤2*J) bd localBd bad u
  have ai:Integrable (fun x=>|h s x-h t x|) (sample P n):=di.abs
  rw [integral_sub ai (integrable_const _),integral_const,measureReal_univ_eq_one,one_smul] at g
  have diff:|(∫x,h s x ∂sample P n)-(∫x,h t x ∂sample P n)|≤
      F*(|1+p*M|/(n:ℝ)^2)+2*J*(L/(n:ℝ)^2)+(s-t)^2:=by
    rw [←integral_sub si ti]
    exact abs_integral_le_integral_abs.trans (sub_le_iff_le_add.mp g)
  rw [abs_sub_comm] at te
  refine (abs_sub_le _ _ _).trans ((add_le_add se
    ((abs_sub_le _ _ _).trans (add_le_add diff te))).trans_eq ?_)
  ring

#print axioms variation_price
end Pop

end SelfNormalized.TwoRunBounds
end
