import LinearizedFaceCovariance
open MeasureTheory Real
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary

/-- A uniform row-moment budget for both the fitted-quantile and deterministic
raw-face linearizations. If h(1+pM) is large, a probability error of order
h(1+pM) already bounds the entire unit interval. -/
theorem faceRow_regular {p:ℕ}[NeZero p](P:RowLaw p){M h K:ℝ}(std:standardRows P)
    (mom:momentBound P 3 M)(hp:0<h)(h1:h≤1)(K0:0≤K)
    (L:Fin p→Fin p→Fin p→ℝ)(bound:∀j i k,|L j i k|≤K):
    let μ:=(P:Measure (Vec p));let z:=faceRow P L h
    let b:=fun j=>∫x,z x j ∂μ;let v:=fun j=>∫x,(z x j-b j)^2 ∂μ
    let A:=(p:ℝ)^2*K;let J:=1+(p:ℝ)*M
    4*(1+4*A+4*A^2)*(h*J)≤1→
    (∀j,Integrable (fun x=>z x j-b j) μ ∧ Integrable (fun x=>(z x j-b j)^2) μ ∧
      Integrable (fun x=>|z x j-b j|^3) μ ∧ (∫x,z x j-b j ∂μ)=0 ∧
      1/2≤v j ∧ v j≤2 ∧ (∫x,(z x j-b j)^2 ∂μ)=v j ∧
      (∫x,|z x j-b j|^3 ∂μ)≤4*(4*(1+A)^3+1)*J):=by
  intro μ z b v A J small
  have a0:0≤A:=by dsimp only [A];positivity
  have j0:0≤(p:ℝ)*M:=(integral_nonneg (fun x:Vec p=>pow_nonneg (norm_nonneg x) _)).trans (sup_third P mom).2
  have j1:1≤J:=by dsimp [J];linarith
  have cp:0≤1+4*A+4*A^2:=by positivity
  let d:=h^2*((p:ℝ)*M)*(1+A)
  have d0:0≤d:=by dsimp only [d];positivity
  have dB:d≤1/4:=by
    have l:h^2*((p:ℝ)*M)≤h*J:=by dsimp only [J];nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hp.le) j0,hp.le]
    have m1:1+A≤1+4*A+4*A^2:=by nlinarith only [a0,sq_nonneg A]
    have fin:=mul_le_mul l m1 (by positivity:0≤1+A) (mul_nonneg hp.le (zero_le_one.trans j1))
    dsimp only [d];nlinarith only [fin,small]
  have d2:d^2≤1/16:=by convert pow_le_pow_left₀ d0 dB 2 using 1 <;> norm_num
  have d3:d^3≤J:=by
    have dv:=pow_le_pow_left₀ d0 dB 3
    norm_num at dv;linarith
  obtain ⟨cov,mm⟩:=faceRow_centered P std mom hp h1 L K0 bound
  intro j
  have entry:=cov j j
  change |(∫x,(z x j-b j)*(z x j-b j) ∂μ)-correl P j j|≤ h*(1+4*A+4*A^2)*J+d^2 at entry
  have idt:(∫x,(z x j-b j)*(z x j-b j) ∂μ)=v j:=by dsimp only [v];simp_rw [sq]
  rw [idt,(std j).2] at entry
  change |v j-1|≤h*(1+4*A+4*A^2)*J+d^2 at entry
  obtain ⟨i1,ze,i2,i3,three⟩:=mm j
  refine ⟨i1,i2,i3,ze,?_,?_,rfl,?_⟩
  · nlinarith only [(abs_le.mp entry).1,small,d2]
  · nlinarith only [(abs_le.mp entry).2,small,d2]
  · change _≤4*(4*(1+A)^3*J+d^3) at three
    nlinarith only [three,d3]
end SelfNormalized.OrdinaryCLT
