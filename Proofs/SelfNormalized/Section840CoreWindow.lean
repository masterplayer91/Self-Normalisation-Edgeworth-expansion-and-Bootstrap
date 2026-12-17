import SelfNormalized.Section840CoreDensity
import SelfNormalized.Section840ChooseConstants
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves
open WildCountSupport.Specification (correl)
set_option maxHeartbeats 3500000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

theorem complex_exp_segment_bound (z w:ℂ):
    ‖Complex.exp z-Complex.exp w‖≤max (exp z.re) (exp w.re)*‖z-w‖:=by
  let v:=z-w
  let f:=fun t:ℂ=>Complex.exp (w+t*v)
  have df(t:ℂ):HasDerivAt f (Complex.exp (w+t*v)*v) t:=by
    have h:HasDerivAt (fun s:ℂ=>w+s*v) v t:=by simpa only [one_mul] using ((hasDerivAt_id t).mul_const v).const_add w
    exact h.cexp
  have a:=norm_image_sub_le_of_norm_deriv_le_segment_01' (f:=fun t:ℝ=>f t)
    (f':=fun t:ℝ=>Complex.exp (w+(t:ℂ)*v)*v)
    (fun t _=>((df t).comp_ofReal).hasDerivWithinAt) (C:=max (exp z.re) (exp w.re)*‖z-w‖) (by
      intro t ht
      rw [norm_mul,Complex.norm_exp]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have eq:(w+(t:ℂ)*v).re=w.re+t*(z.re-w.re):=by simp [v,Complex.add_re,Complex.mul_re]
      rw [eq]
      rcases le_total w.re z.re with b|b
      · have l:=mul_le_of_le_one_left (sub_nonneg.mpr b) ht.2.le
        exact (exp_le_exp.mpr (by linarith only [l])).trans (le_max_left ..)
      · have l:=mul_nonpos_of_nonneg_of_nonpos ht.1 (sub_nonpos.mpr b)
        exact (exp_le_exp.mpr (by linarith only [l])).trans (le_max_right ..))
  simpa only [f,v,Complex.ofReal_one,one_mul,add_sub_cancel,Complex.ofReal_zero,zero_mul,add_zero] using a


namespace EvenFit
theorem shifted (w u v:ℂ) {m:ℝ} (hw:‖Complex.exp w‖≤m)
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


namespace Motion
variable {T:ℝ}
theorem coef_bound (n p:ℕ) (t:Vec k) :
    |coef n p t|≤√(k:ℝ)*√(logSize n p)*√(energy t):=by
  have bd:(∑j,t j)^2≤k*energy t:=by
    simpa [energy] using (sum_mul_sq_le_sq_mul_sq univ (fun _=>(1:ℝ)) t)
  have e:=sqrt_le_sqrt bd
  rw [sqrt_sq_eq_abs, Real.sqrt_mul (Nat.cast_nonneg _)] at e
  rw [coef,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_right e (sqrt_nonneg _)).trans_eq (by ring)

def window (k n p:ℕ) (L b ρ T:ℝ) : Prop :=
  2*b*(√(k:ℝ)*√(logSize n p)*(1+L)) ≤ cushion ρ * √n ∧
  √(k:ℝ)*√(logSize n p)*(1+L)*T ≤ cushion ρ * n

theorem band_of_window [NeZero n] (t:Vec k) (bp:0<b) (ln:0≤L)
    (w:window k n p L b ρ T) (en:√(energy t)≤T) :
    freqBand n L b ρ (coef n p t) t := by
  let z:=√(k:ℝ)*√(logSize n p)*(1+L)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  have q:|coef n p t/n| *(1+L)≤ z*√(energy t)/n := by
    rw [abs_div,abs_of_pos np,div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (coef_bound n p t)
      (by positivity:0≤1+L)) np.le).trans_eq (by unfold z;ring)
  refine ⟨(mul_le_mul_of_nonneg_left q (by positivity:0≤2*b)).trans ?_,q.trans
    ((div_le_iff₀ np).mpr ((mul_le_mul_of_nonneg_left en (by unfold z;positivity)).trans w.2))⟩
  rw [sqrt_div (e_non t),←mul_div_assoc,←mul_div_assoc,div_le_div_iff₀ np sp]
  have m:=mul_le_mul_of_nonneg_right w.1 (by positivity : 0≤√(energy t)*√n)
  change 2*b*z*_≤_ at m
  convert m using 1
  · ring
  · linear_combination -cushion ρ*√(energy t)*sq_sqrt np.le


end Motion
end EvenFit
end OrdinaryWildThreeHalves
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

def packet (n:ℕ) (X Y:ℝ) := (n:ℝ)*(exp 1*(X+16*Y))
def bill (n:ℕ) (V B c R:ℝ) :=
  packet n (rawFee n V B c R 4) ((V^2/n)^2) +
    ((n:ℝ)*(exp 1*rawFee n V B c R 3))^2

theorem price_positive (n p k:ℕ) {K E a:ℝ} (kn:0≤K) (en:0≤E) (ln:0≤L) (mn:0≤M)
    (ap:0<a) (kp:0<κ) (up:0<U) (Y ρ c:ℝ) :
    0≤priceOrtho n p k K E c L M a κ U Y ρ := by
  have cz:=costK_nn n p k kn en c ln mn
  unfold priceOrtho integralK geom fitIntegral fitAbsorb fitRate;positivity

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}

variable {K B E c R u:ℝ}
theorem rate_pos' (n p:ℕ) [NeZero n] [NeZero p] : 0<rate n p := by
  rw [rate_sqrt_form]
  have u:=zero_lt_one.trans_le (logSize_ge_one n p)
  have v:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  positivity

theorem scales (n p:ℕ) [NeZero n] [NeZero p] (kn:0≤K) :
    let D:=logSize n p
    let r:=rate n p
    n * (K*√D/√n)^3 = K^3*r ∧
    n * (K*√D/√n)^4 ≤ K^4*r^2 ∧
    n * ((K*√D)^2/n)^2 ≤ K^4*r^2 ∧ K*√D/√n ≤ K*r := by
  intro D r
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have sp:=sqrt_pos.mpr np
  have du:1≤D:=logSize_ge_one n p
  have dn:=zero_le_one.trans du
  have r2:r^2=D^3/n:=rate_squared
  have r1:r=D*√D/√n:=rate_sqrt_form
  have q: K^4*D^2/n ≤ K^4*r^2 := by
    rw [r2,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ du (by decide:2≤3)) (by positivity)) np.le
  refine ⟨?_,le_trans (le_of_eq ?_) q,le_trans (le_of_eq ?_) q,?_⟩
  · rw [r1,div_pow,mul_pow,pow_succ (√D) 2,pow_succ (√(n:ℝ)) 2,sq_sqrt dn,sq_sqrt np.le]
    field_simp;ring
  · rw [div_pow,mul_pow,show 4=2*2 by rfl,pow_mul (√D),pow_mul (√(n:ℝ)),sq_sqrt dn,sq_sqrt np.le]
    field_simp;ring
  · rw [div_pow,mul_pow,sq_sqrt dn];field_simp;ring
  · rw [r1,←mul_div_assoc]
    exact div_le_div_of_nonneg_right ((le_mul_of_one_le_right kn du).trans_eq (by ring : K*D=K*D)
      |> fun e=> (mul_le_mul_of_nonneg_right e (sqrt_nonneg D)).trans_eq (by ring)) sp.le

end OrdinaryWildThreeHalves.EvenFit.Signed
end
open Real MeasureTheory ProbabilityTheory Set Filter Finset
open scoped BigOperators ENNReal NNReal Topology
noncomputable section
namespace OrdinaryWildThreeHalves.EvenFit.Signed
open OrdinaryWildThreeHalves TwoSided
open OrdinaryWildThreeHalves.Calibration.Endpoints.Strip (projectedGap)
open Motion Section813
open One.Refit (contour)
open WildOrthantGeometry (bil)
set_option maxHeartbeats 2600000
variable {m k n p:ℕ} {P:ProbabilityMeasure (Vec p)} {h:Vec p→ℝ} {M κ U L A D b ρ u:ℝ}
variable {K B E c R u:ℝ}
variable [NeZero n] [NeZero p]

theorem fees (kn:0≤K) (en:0≤E) (rn:0≤R) (c:ℝ)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2) :
    let r:=rate n p
    let V:=K*√(logSize n p)
    n*rawFee n V B c R 3 ≤ fare c K E R 3*r ∧
    n*rawFee n V B c R 4 ≤ fare c K E R 4*r^2 := by
  intro r V
  have rp:=rate_pos' n p
  have bu:n*B≤E*r:=bc.trans (mul_le_mul_of_nonneg_left
    (show (rate n p)^2≤rate n p by nlinarith) en)
  have cn:=cost_nn c
  have a:=scales n p (show 0≤2*K by positivity)
  have f(i:ℕ)(y:ℝ)(v:n*(2*K*√(logSize n p)/√n)^i≤(2*K)^i*y) (bb:n*B≤E*y):
      n*rawFee n V B c R i ≤ fare c K E R i*y := by
    have d:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
       (add_le_add (mul_le_mul_of_nonneg_left v (by norm_num:(0:ℝ)≤64)) bb) cn) rn
    unfold rawFee fee fare V
    convert d using 1 <;>ring
  exact ⟨f 3 r a.1.le bu,f 4 (r^2) a.2.1 bc⟩

theorem bill_bound (kn:0≤K) (en:0≤E) (rn:0≤R) (bn:0≤B) (c:ℝ)
    (ru:rate n p≤1) (bc:n*B≤E*(rate n p)^2) :
    bill n (K*√(logSize n p)) B c R ≤ leading c K E R * (rate n p)^2 := by
  obtain ⟨u,v⟩:=fees kn en rn c ru bc
  have t:=(scales n p kn).2.2.1
  have f:0≤(n:ℝ)*rawFee n (K*√(logSize n p)) B c R 3:=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (fee_nn _ (by positivity) bn _) rn)
  have g:=pow_le_pow_left₀ f u 2
  unfold bill leading packet
  linarith only [mul_le_mul_of_nonneg_left g (sq_nonneg (exp 1)),
    mul_le_mul_of_nonneg_left t (exp_nonneg 1),mul_le_mul_of_nonneg_left v (exp_nonneg 1)]

end OrdinaryWildThreeHalves.EvenFit.Signed
end
