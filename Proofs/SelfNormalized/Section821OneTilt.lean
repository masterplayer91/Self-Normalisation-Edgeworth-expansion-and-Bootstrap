import SelfNormalized.Section821OneSigned

open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.One
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open SelfNormalized.WildCube (curve)
open Section811
set_option maxHeartbeats 450000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c t s z L b q:ℝ}

variable {η hi a H C:ℝ}
open Section811.Bridge

def recenterConst (M B H C:ℝ):=
  3*(varC 1 H C + (B^2+1)^2*(varC M H C+2)+varC 1 H C)

theorem recenter_cost_le [NeZero n] [NeZero p] (mn:0≤M) (B H:ℝ)
    (ac:|a|≤C*√(logSize n p)/√n):
    recenterCost n M B H a ≤ recenterConst M B H C*(logSize n p/n):=by
  have d1:=logSize_ge_one n p
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have dp:=zero_le_one.trans d1
  have h:=var_le (L:=H) (show n≤3*n by omega) zero_le_one d1 ac
  have g:=var_le (L:=H) (show n≤3*n by omega) mn d1 ac
  have e:1/(n:ℝ)≤1:=(div_le_one (by positivity)).mpr np
  have z:0≤varianceCost n M H a:=by unfold varianceCost;positivity
  have f:1/(n:ℝ)≤logSize n p/n:=div_le_div_of_nonneg_right d1 (Nat.cast_nonneg _)
  have u:((B^2+1)^2/n)*(varianceCost n M H a+2)≤(B^2+1)^2*
      ((varC M H C+2)*(logSize n p/n)):=by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have d:=mul_le_mul_of_nonneg_left e z
    rw [mul_one,←mul_div_assoc,mul_one] at d
    rw [add_div,add_mul]
    exact add_le_add (d.trans g) ((show (2:ℝ)/n=2*(1/n) by ring).le.trans
      (mul_le_mul_of_nonneg_left f (by norm_num)))
  unfold recenterCost recenterConst
  linarith only [h,u]

theorem recenter_tilt [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (wt:weightClass ν B) (kp:0<κ) (up:0<U) (mn:0≤M)
    (ep:0<η) (A:Matrix (Fin p) (Fin p) ℝ)
    (fac:∀i j,(∑l,A i l*A j l)=WildCountSupport.Specification.correl P i j)
    (cent:curve A s∈Icc η (1-η)) (hp:0≤hi) (acap:|a| *hi≤H)
    (ac:|a|≤C*√(logSize n p)/√n) (ℓ:Fin p) (L:ℝ):
    Charge ((tiltedRows P n a hi ℓ).prod (sample ν n))
      (fun z=>maskFactor κ U L*logSize n p*recenterBill A s z.1 z.2)
      (maskFactor κ U L*sumBudget U η (exp 4)*
        (2*recenterConst M B H C)*(logSize n p^2/n)):=by
  let μ:=(tiltedRows P n a hi ℓ).prod (sample ν n)
  let R:=recenterConst M B H C*(logSize n p/n)
  have dn:=zero_le_one.trans (logSize_ge_one n p)
  have rn:0≤R:=by unfold R recenterConst varC;positivity
  have h(j:Fin p):Charge μ (fun z=>centerBill z.1 z.2 j) R:=by
    have u:=center_charge (n:=n) data wt hp acap ℓ j
    exact ⟨u.meas,u.nn,u.int,u.est.trans (recenter_cost_le mn B H ac)⟩
  let W:=weight A s (exp 4)
  let F:=fun (J:Finset (Fin p)) (z:Rows n p×Vec n)=>
    W J*(J.card*(2*∑i,centerBill z.1 z.2 (coreIndex J i)))
  have u(J:Finset (Fin p)):Charge μ (F J) (W J*(J.card*(2*(J.card*R)))):=
    (((sum_charge (μ:=μ) (b:=R) (k:=J.card) (f:=fun i (z:Rows n p×Vec n)=>centerBill z.1 z.2 (coreIndex J i)) (fun i=>h (coreIndex J i))).mul
      (by norm_num:(0:ℝ)≤2)).mul (Nat.cast_nonneg J.card)).mul (weight_nn (exp_nonneg 4) A s J)
  have q:Charge μ (fun z=>∑J,F J z) (sumBudget U η (exp 4)*(2*R)):=by
    refine ⟨Finset.measurable_sum _ (fun J _=>(u J).meas),fun x=>sum_nonneg
      (fun J _=>(u J).nn _),integrable_finset_sum _ (fun J _=>(u J).int),?_⟩
    rw [integral_finset_sum _ (fun J _=>(u J).int)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (weight_bound data fac up ep
      (exp_nonneg 4) cent) (by positivity))
    rw [sum_mul]
    apply sum_le_sum;intro J _
    have l:(J.card:ℝ)^2≤(1+(J.card:ℝ))^9:=by
      refine (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_left zero_le_one) 2).trans ?_
      exact pow_le_pow_right₀ (by simp) (by decide)
    apply (u J).est.trans
    have e:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l (weight_nn (exp_nonneg 4) A s J))
      (show 0≤2*R by positivity)
    unfold W;exact le_trans (le_of_eq (by ring)) e
  have f:=q.mul (mul_nonneg (mask_factor_nn kp U L) dn)
  exact ⟨f.meas,f.nn,f.int,f.est.trans_eq (by unfold R;ring)⟩

end OrdinaryWildThreeHalves.EvenFit.One
