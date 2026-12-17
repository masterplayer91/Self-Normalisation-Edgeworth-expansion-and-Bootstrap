import CenteredFaceClass
import EndpointClass
open MeasureTheory Real Set Finset
open scoped BigOperators Classical Matrix
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalOrdinary OrdinaryCLT EmpiricalThird EmpiricalEndpoint
/-- The centered face row has a third moment linear in the uncentered parent's
third moment on the only range where the desired numerical bound is small. -/
theorem linear_face_class (p:ℕ)[NeZero p]{κ Λ B:ℝ}(kp:0<κ)(bp:0≤B):
    ∃C r:ℝ,0<C ∧ 0<r ∧ ∀(P:RowLaw p){M h:ℝ},0≤M→standardRows P→momentBound P 3 M→spectralBounds P κ Λ→
    ∀L:Fin p→Fin p→Fin p→ℝ,(∀j i k,|L j i k|≤B)→0<h→h≤1→h*(1+p*M)≤r→
    let μ:=(P:Measure (Vec p));let Y:=faceRow P L h;let b:=fun j=>∫x,Y x j ∂μ
    let Q:=centeredLaw (P:Measure (Vec p)) Y (faceRow_meas P L h) b
    (∀j,(∫z:Vec p,z j ∂(Q:Measure (Vec p)))=0) ∧ momentBound Q 3 (C*(1+p*M)) ∧
    (∀i j,correl Q i j=∫x,(Y x i-b i)*(Y x j-b j) ∂μ) ∧ spectralBounds Q (κ/2) (Λ+κ/2):=by
  let a:ℝ:=(p:ℝ)^2*B
  let V:=1+a
  let T:=1+4*a+4*a^2+V^2
  let C:=20*V^3
  let r:=min 1 (κ/(2*p*T))
  have ap:0≤a:=by dsimp [a];positivity
  have vp:0<V:=by dsimp [V];linarith
  have tp:0<T:=by dsimp only [T];positivity
  have pp:0<(p:ℝ):=by exact_mod_cast NeZero.pos p
  have rr:0<r:=lt_min zero_lt_one (div_pos kp (by positivity))
  refine ⟨C,r,by dsimp only [C];positivity,rr,?_⟩
  intro P M h mp std mom spec L bd hp h1 small μ Y b Q
  let J:=1+(p:ℝ)*M
  let e:=h*J
  let d:=h^2*((p:ℝ)*M)*V
  have j1:1≤J:=by dsimp only [J];linarith only [mul_nonneg pp.le mp]
  have ep:0≤e:=mul_nonneg hp.le (by linarith)
  have e1:e≤1:=small.trans (min_le_left _ _)
  have ds:d≤e*V:=by
    apply mul_le_mul_of_nonneg_right _ vp.le
    have ph:h^2≤h:=by nlinarith only [mul_le_mul_of_nonneg_right h1 hp.le]
    dsimp only [e,J];nlinarith only [mul_le_mul_of_nonneg_right ph (mul_nonneg pp.le mp),hp.le]
  have dp:0≤d:=by dsimp only [d];positivity
  have dV:d≤V:=ds.trans (mul_le_of_le_one_left vp.le e1)
  have d2:d^2≤e*V^2:=by
    apply (pow_le_pow_left₀ dp ds 2).trans;rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _);nlinarith only [mul_le_mul_of_nonneg_right e1 ep]
  have orig:=faceRow_centered P std mom hp h1 L bp bd
  have third(i):∫x,|Y x i-b i|^3 ∂μ≤C*J:=by
    apply ((orig.2 i).2.2.2.2).trans
    change 4*(4*V^3*J+d^3)≤C*J
    have s3: d^3≤V^3*J:=(pow_le_pow_left₀ dp dV 3).trans (le_mul_of_one_le_right (pow_nonneg vp.le _) j1)
    dsimp only [C];linarith only [s3]
  have Qbase:=centeredLaw_inputs μ Y (faceRow_meas P L h) b (fun i=>(orig.2 i).2.1)
    (fun i=>⟨(orig.2 i).2.2.2.1,third i⟩)
  have de(i j):|correl Q i j-correl P i j|≤e*T:=by
    rw [Qbase.2.2];apply (orig.1 i j).trans
    change h*(1+4*a+4*a^2)*J+d^2≤e*T
    dsimp only [T];nlinarith only [d2,show h*(1+4*a+4*a^2)*J=e*(1+4*a+4*a^2) by dsimp [e];ring]
  have mag:(p:ℝ)*(e*T)≤κ/2:=by
    have h':e≤κ/(2*p*T):=small.trans (min_le_right _ _)
    have t':= (le_div_iff₀ (show 0<(2*(p:ℝ)*T) by positivity)).mp h'
    calc (p:ℝ)*(e*T)=e*(2*p*T)/2:=by ring
         _≤_:=div_le_div_of_nonneg_right t' (by norm_num)
  have sp:=spectral_perturb P Q spec de
  refine ⟨Qbase.1,Qbase.2.1,Qbase.2.2,?_⟩
  intro u;obtain ⟨l,r⟩:=sp u
  have n:0≤∑i,u i^2:=sum_nonneg (fun j _=>sq_nonneg _)
  exact ⟨(mul_le_mul_of_nonneg_right (show κ/2≤κ-p*(e*T) by linarith only [mag]) n).trans l,
    r.trans (mul_le_mul_of_nonneg_right (by linarith only [mag]) n)⟩

end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.linear_face_class
