import SelfNormalized.Section818LargeNorm
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit
open OrdinaryWildThreeHalves WildTangentStrip RetainedSieve TwoSided FineStrip
open WildOrthantGeometry (bil)
set_option maxHeartbeats 1600000
variable {k n p:ℕ} {ν:ProbabilityMeasure ℝ} {B M κ U c:ℝ}

theorem large_norm [NeZero n] [NeZero p] {P:ProbabilityMeasure (Vec p)}
    (data:dataClass P M κ U) (kp:0<κ) (up:0<U) (A:Fin k→Vec p) (J:Fin k↪Fin p)
    (fac:∀j l,(∑i,A j i*A l i)=pop J P j l) (x:Rows n p) {b t:ℝ} (bp:0<b) (bu:b≤1)
    (keep:∀j,x∉omittedColumn b (J j)) (tn:|t|≤n):
    fitSignedNorm P A J x t ≤ fitNormBase κ * ((2*n*p:ℕ):ℝ)^3 :=by
  let S:=2*(n:ℝ)^2
  have np:1≤(n:ℝ):=by exact_mod_cast NeZero.pos n
  have so:1≤S:=by unfold S;nlinarith
  have le:2*(n:ℝ)≤S:=by unfold S;nlinarith
  have z:=large_entry data A J fac x bp bu keep
  have e:=large_l2 (t:=t) (S:=S) kp (fit_dual_energy data kp up A J fac)
    (fun j l=>(z j l).trans le)
    (fun j=>(mul_le_mul tn (z j j) (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq
      (by unfold S; ring))
    (by simpa using Fintype.card_le_of_injective _ J.injective) so
  have h:0≤fitNormBase κ:=sqrt_nonneg _
  have lim:=Real.sqrt_le_iff.mpr ⟨by have:=zero_le_one.trans so;positivity,e.bound⟩
  refine lim.trans ?_
  push_cast
  have a:4*(n:ℝ)^2 ≤8*(n:ℝ)^3:=by
    nlinarith only [pow_le_pow_right₀ np (by decide:2≤3),sq_nonneg (n:ℝ)]
  unfold S
  linarith only [mul_le_mul_of_nonneg_right a
    (show 0≤fitNormBase κ*(p:ℝ)^3 by positivity)]

theorem large_noise_slack [NeZero n] [NeZero p] {a m N : ℝ}
    (hm : 20 ≤ m) (nn : 0 ≤ N) (ub : N ≤ fitNormBase κ * ((2*n*p:ℕ):ℝ)^3)
    (k1 : 1 ≤ k) (ku : k ≤ p) :
    fitNoise k a N (m*k*logSize n p) ≤ fitNoiseConst a κ * rate n p^2 *
      ((exp (logSize n p))^k)⁻¹ := by
  let D := logSize n p
  let q:=2*n*p
  have hg:p≤q:=by
    unfold q
    exact Nat.le_mul_of_pos_left _ (by have:=NeZero.pos n;omega)
  have qp:0<q:=(NeZero.pos p).trans_le hg
  letI:NeZero q:=⟨qp.ne'⟩
  have d1 : 1 ≤ D := logSize_ge_one n p
  have dn : 0 ≤ D := by linarith
  have np : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have pp : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have qn : 0 < (q:ℝ) := by exact_mod_cast qp
  have k1' : 1 ≤ (k:ℝ) := by exact_mod_cast k1
  have kD : D ≤ k*D := le_mul_of_one_le_left dn k1'
  have lq : log q ≤ D := by
    unfold D q logSize
    push_cast
    rw [log_mul (by positivity) pp.ne',log_mul (by norm_num) np.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num:(0:ℝ)<2)]
  have ln : log n ≤ D := by unfold D logSize;linarith [Real.log_natCast_nonneg p]
  have u : (q:ℝ)^4*exp (-(m*k*D)/2) ≤ 1/(n:ℝ)*(exp D ^ k)⁻¹ := by
    rw [show (q:ℝ)^4 = exp (4*log q) by
          simpa [exp_log qn] using (Real.exp_nat_mul (log q) 4).symm,
        show 1/(n:ℝ) = exp (-log n) by rw [exp_neg,exp_log np,one_div],
        ←Real.exp_nat_mul,←exp_neg,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    linarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ (k:ℝ)*D by positivity),kD,lq,ln,dn]
  have b : 1/(n:ℝ) ≤ rate n p^2 := by
    rw [rate_squared]
    exact div_le_div_of_nonneg_right (one_le_pow₀ d1) np.le
  refine (fit_noise_price (p:=q) a κ (by unfold logSize; have := logSize_ge_one n p; unfold logSize at this; positivity)
    nn ub k1 (ku.trans hg)).trans ?_
  rw [mul_assoc (fitNoiseConst a κ)]
  exact mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_right b (by positivity)))
    (fit_noise_const_nn ..)

end OrdinaryWildThreeHalves.EvenFit
end
