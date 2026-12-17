import StableGaussianOrthants
import LinearizedFaceCovariance
import EmpiricalMatchedRows
open MeasureTheory Real Set Finset
open scoped BigOperators Matrix
noncomputable section
namespace SelfNormalized.EmpiricalThird
open Experiments Specification OrdinaryCLT EmpiricalGaussian EmpiricalOrdinary ProjectedSandwich

/-- The centered Gaussian reference to the *actual* masked affine fitted row
can be replaced by the original Gaussian, paying a constant times
h(1+pM₃). The fitted constants are linear in M₃, even at atomic parents. -/
theorem gaussian_face_rate (p:ℕ)[NeZero p]{κ K B:ℝ}(kp:0<κ)(Kp:0<K)(bp:0≤B):
    ∃C:ℝ,0<C ∧ ∀(n:ℕ)(h:ℝ),0<h→h≤1→(n:ℝ)*h^2=1→
    ∀(P:RowLaw p){M:ℝ},standardRows P→momentBound P 3 M→
    ∀(A:Matrix (Fin p) (Fin p) ℝ),A*A.transpose=correl P→spectrum (A*A.transpose) κ K→
    ∀L:Fin p→Fin p→Fin p→ℝ,(∀j i k,|L j i k|≤B)→
    let μ:=(P:Measure (Vec p));let Y:=faceRow P L h;let b:=fun j=>∫x,Y x j ∂μ
    ∀D:Matrix (Fin p) (Fin p) ℝ,(∀i j,(D*D.transpose) i j=∫x,(Y x i-b i)*(Y x j-b j) ∂μ)→
    ∀t:Vec p, |cdf (factorLaw D) (fun j=>t j-n*h*b j)-cdf (factorLaw A) t|≤C*(h*(1+p*M)):=by
  obtain ⟨C,cp,stable⟩:=stable_gaussian_orthants p kp Kp
  let a:ℝ:=(p:ℝ)^2*B
  let F:=1+4*a+4*a^2
  let V:=1+a
  have ap:0≤a:=by dsimp only [a];positivity
  have vp:0≤V:=by dsimp only [V];positivity
  let cost:=max 1 (C*(F+V^2+V))
  refine ⟨cost,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro n h hp h1 scale P M std mom A gram sp L Lb μ Y b D fac t
  let J:ℝ:=(p:ℝ)*M
  let r:=h*(1+J)
  have jp:0≤J:=(integral_nonneg (fun x:Vec p=>pow_nonneg (norm_nonneg x) 3)).trans (EmpiricalOrdinary.sup_third P mom).2
  have rp:0≤r:=by dsimp only [r];positivity
  have unit(Q:Measure (Vec p))[IsProbabilityMeasure Q](w:Vec p):0≤cdf Q w ∧ cdf Q w≤1:=⟨measureReal_nonneg,measureReal_le_one⟩
  by_cases small:r≤1
  · let d:=h^2*J*V
    have dp:0≤d:=by dsimp only [d];positivity
    have hj:h*J≤r:=by dsimp only [r];nlinarith only [hp]
    have dsmall:d≤r*V:=by
      dsimp only [d];apply mul_le_mul_of_nonneg_right _ vp
      have hjp:0≤h*J:=mul_nonneg hp.le jp
      nlinarith only [mul_le_mul_of_nonneg_right h1 hjp,hj]
    have sq:d^2≤r*V^2:=by
      apply (pow_le_pow_left₀ dp dsmall 2).trans
      rw [mul_pow];apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      nlinarith only [mul_le_mul_of_nonneg_right small rp]
    have drift(j:Fin p):|b j|≤d:=faceRow_drift P std mom hp L Lb j
    have shift(j:Fin p):|(t j-(n:ℝ)*h*b j)-t j|≤r*V:=by
      rw [sub_sub_cancel_left,abs_neg,abs_mul,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hp.le)]
      calc (n:ℝ)*h*|b j|≤n*h*d:=mul_le_mul_of_nonneg_left (drift j) (mul_nonneg (Nat.cast_nonneg _) hp.le)
           _ = (n*h^2)*(h*J)*V:=by dsimp only [d];ring
           _ ≤ r*V:=by rw [scale,one_mul];exact mul_le_mul_of_nonneg_right hj vp
    have diff:= (faceRow_centered P std mom hp h1 L bp Lb).1
    have close(i j):|(D*D.transpose) i j-(A*A.transpose) i j|≤r*(F+V^2):=by
      rw [fac,gram]
      apply (diff i j).trans
      change h*F*(1+J)+d^2≤r*(F+V^2)
      rw [mul_add r F (V^2)];change h*F*(1+J)+d^2≤(h*(1+J))*F+r*V^2
      linarith only [sq,show h*F*(1+J)=h*(1+J)*F by ring]
    have fp:0≤F:=by dsimp only [F];positivity
    have ref:=stable A D (fun i=>by rw [gram];exact (std i).2) sp _ _
      (mul_nonneg rp (add_nonneg fp (sq_nonneg V))) (mul_nonneg rp vp) close _ _ shift
    apply ref.trans
    calc C*(r*(F+V^2)+r*V)=(C*(F+V^2+V))*r:=by ring
         _≤cost*r:=mul_le_mul_of_nonneg_right (le_max_right ..) rp
  · have uv:=unit (factorLaw D) (fun j=>t j-(n:ℝ)*h*b j);have vt:=unit (factorLaw A) t
    have one:|cdf (factorLaw D) (fun j=>t j-(n:ℝ)*h*b j)-cdf (factorLaw A) t|≤1:=abs_le.2 ⟨by linarith,by linarith⟩
    exact one.trans ((lt_of_not_ge small).le.trans (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right (show (1:ℝ)≤cost from le_max_left ..) rp)))
end SelfNormalized.EmpiricalThird
#print axioms SelfNormalized.EmpiricalThird.gaussian_face_rate
