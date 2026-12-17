import EmpiricalCovarianceInverse
open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalGaussian
open Experiments Specification OperatorCylinder ProjectedSandwich
open GaussianOrthant (bil)

def spectrum {p:ℕ}(R:Matrix (Fin p) (Fin p) ℝ)(κ K:ℝ):Prop:=
  ∀x,κ*qsize x≤bil R x x ∧ bil R x x≤K*qsize x

theorem corr_critical (p:ℕ) (s:Bool){η κ K:ℝ}(ηp:0<η)(ηu:η≤1/2)(kp:0<κ)(Kp:0<K):
    ∃C:ℝ,0<C ∧ ∀(A D:Matrix (Fin (p+1)) (Fin (p+1)) ℝ),
    let R:=A*A.transpose; let S:=D*D.transpose
    (∀i,R i i=1) → (∀i,S i i=1) →
    spectrum R κ K → spectrum S κ K →
    ∀ε:ℝ,0≤ε → (∀i j,|S i j-R i j|≤ε) →
    ∀a∈Icc η (1-η),∀b∈Icc η (1-η),
    diagonalCdf A s (critical A s a)=a ∧ |critical A s a-critical D s b|≤C*(|a-b|+ε):=by
  obtain ⟨C,cp,est⟩:=central_quantile p s ηp ηu (inv_pos.mpr Kp) (inv_pos.mpr kp)
  let T:=((p+1:ℕ):ℝ)^2*κ⁻¹^2
  have tp:0≤T:=by dsimp [T];positivity
  refine ⟨C*(1+T),by positivity,?_⟩
  intro A D R S da dd sp dp ε ep diff a ha b hb
  have sym(B:Matrix (Fin (p+1)) (Fin (p+1)) ℝ)(i j:Fin (p+1)):
      (B*B.transpose) i j=(B*B.transpose) j i:=by simp [Matrix.mul_apply,mul_comm]
  obtain ⟨ir,_,lr,hr⟩:=GaussianOrthant.covariance_precision_bounds R (sym A) kp Kp (fun x=>(sp x).1) (fun x=>(sp x).2)
  obtain ⟨is,_,ls,hs⟩:=GaussianOrthant.covariance_precision_bounds S (sym D) kp Kp (fun x=>(dp x).1) (fun x=>(dp x).2)
  have inv:=inverse_perturb R S R⁻¹ S⁻¹ (sym A) ir is kp ep (fun x=>(sp x).1) (fun x=>(dp x).1) diff
  have ev:=est A R⁻¹ D S⁻¹ da dd ir is lr hr ls hs (T*ε) (mul_nonneg tp ep) inv a ha b hb
  exact ⟨ev.1,ev.2.trans (by nlinarith only [mul_nonneg (mul_nonneg cp.le tp) (abs_nonneg (a-b)),mul_nonneg cp.le ep])⟩

/-- For matrices of unstandardized second moments normalize before taking a critical value. -/
def standardized {p:ℕ}(C:Matrix (Fin p) (Fin p) ℝ)(i j:Fin p):ℝ:=C i j/(sqrt (C i i)*sqrt (C j j))
private theorem sqrt_diff {a b l:ℝ}(lp:0<l)(la:l≤a)(lb:l≤b):
    |sqrt a-sqrt b|≤ |a-b|/sqrt l:=by
  have t:sqrt l≤sqrt a+sqrt b:=(sqrt_le_sqrt la).trans (le_add_of_nonneg_right (sqrt_nonneg _))
  have eq:(sqrt a-sqrt b)*(sqrt a+sqrt b)=a-b:=by nlinarith only [sq_sqrt (lp.le.trans la),sq_sqrt (lp.le.trans lb)]
  apply (le_div_iff₀ (sqrt_pos.mpr lp)).2
  exact (mul_le_mul_of_nonneg_left t (abs_nonneg _)).trans_eq (by rw [←abs_of_nonneg (add_nonneg (sqrt_nonneg a) (sqrt_nonneg b)),←abs_mul,eq])

theorem normalize_matrix {p:ℕ}(S Q:Matrix (Fin p) (Fin p) ℝ){l K ε:ℝ}(lp:0<l)(Kp:0≤K)(ep:0≤ε)
    (dS:∀i,l≤S i i)(dQ:∀i,l≤Q i i)(Sb:∀i j,|S i j|≤K)
    (entry:∀i j,|Q i j-S i j|≤ε)(i j:Fin p):
    |standardized Q i j-standardized S i j|≤(1/l+2*K/l^2)*ε:=by
  let r:=(sqrt l)⁻¹
  have rp:0<r:=inv_pos.mpr (sqrt_pos.mpr lp)
  let x(t:ℝ):=(sqrt t)⁻¹
  have pos (t:ℝ)(lt:l≤t):0≤x t:=by dsimp [x];positivity
  have upper (t:ℝ)(lt:l≤t):x t≤r:=inv_anti₀ (sqrt_pos.mpr lp) (sqrt_le_sqrt lt)
  have sq:r^2=1/l:=by dsimp [r];rw [inv_pow,sq_sqrt lp.le,one_div]
  have dif (a b:ℝ)(la:l≤a)(lb:l≤b)(d:|a-b|≤ε):|x a-x b|≤r^3*ε:=by
    have id:x a-x b=(sqrt b-sqrt a)*x a*x b:=by
      dsimp [x];field_simp [(sqrt_pos.mpr (lp.trans_le la)).ne',(sqrt_pos.mpr (lp.trans_le lb)).ne']
    rw [id,abs_mul,abs_mul,abs_of_nonneg (pos _ la),abs_of_nonneg (pos _ lb)]
    have z:=sqrt_diff lp lb la;rw [abs_sub_comm b,div_eq_mul_inv] at z
    calc _≤((ε*r)*r)*r:=mul_le_mul (mul_le_mul (z.trans (mul_le_mul_of_nonneg_right d rp.le)) (upper _ la)
                      (pos _ la) (mul_nonneg ep rp.le)) (upper _ lb) (pos _ lb) (by positivity)
         _=_:=by ring
  let X:=x (Q i i);let Y:=x (Q j j);let Z:=x (S i i);let W:=x (S j j)
  have dX:=dif _ _ (dQ i) (dS i) (entry i i);have dY:=dif _ _ (dQ j) (dS j) (entry j j)
  have e:standardized Q i j-standardized S i j=(Q i j-S i j)*X*Y + S i j*((X-Z)*Y+Z*(Y-W)):=by
    dsimp [standardized,X,Y,Z,W,x];field_simp <;> ring
  rw [e]
  have a:|(Q i j-S i j)*X*Y|≤ε*r*r:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (pos _ (dQ i)),abs_of_nonneg (pos _ (dQ j))]
    exact mul_le_mul (mul_le_mul (entry i j) (upper _ (dQ i)) (pos _ (dQ i)) ep) (upper _ (dQ j)) (pos _ (dQ j)) (mul_nonneg ep rp.le)
  have b:|(X-Z)*Y+Z*(Y-W)|≤(r^3*ε)*r+r*(r^3*ε):=by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (pos _ (dQ j)),abs_of_nonneg (pos _ (dS i))]
    exact add_le_add (mul_le_mul dX (upper _ (dQ j)) (pos _ (dQ j)) (by positivity))
      (mul_le_mul (upper _ (dS i)) dY (abs_nonneg _) rp.le)
  apply (abs_add_le ..).trans
  rw [abs_mul (S i j)]
  apply (add_le_add a (mul_le_mul (Sb i j) b (abs_nonneg _) Kp)).trans_eq
  have four:r^4=1/l^2:=by rw [show r^4=(r^2)^2 by ring,sq];ring
  linear_combination ε*sq+ (2*K*ε)*four
end SelfNormalized.EmpiricalGaussian
