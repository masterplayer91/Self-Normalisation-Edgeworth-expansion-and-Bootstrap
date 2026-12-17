import SignedRowSymbol
open MeasureTheory ProbabilityTheory Real Complex Finset
open scoped Matrix BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion OperatorCylinder Specification FixedDimension ProjectionDisk CutProjection RowCoefficient Experiments
open ProjectedSandwich (factorLaw)

theorem actual_signed_linear_central {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X:Ω→V k)(xm:Measurable X)(r:Ω→ℝ)(rm:Measurable r)(P:RowLaw k)
    (A:Matrix (Fin k) (Fin k) ℝ){B M β κ K c M₃:ℝ}(Bp:0≤B)(mp:0≤M)
    (kp:0<κ)(Kp:0<K)(cl:c≤κ/2)(n:ℕ)(hn:0<n)(bb:(n:ℝ)⁻¹≤β)
    (std:standardRows P)(sp:spectralBounds P κ K)(mom:momentBound P 3 M₃)
    (fac:∀i j,(∑l,A i l*A j l)=correl P i j)
    (ix:∀j,Integrable (fun x=>X x j) μ)(xc:∀j,∫x,X x j ∂μ=0)
    (xi:∀i j,Integrable (fun x=>X x i*X x j) μ)
    (cov:∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)
    (ti:∀i j l,Integrable (fun x=>X x i*X x j*X x l) μ)
    (thirds:∀i j l,(∫x,X x i*X x j*X x l ∂μ)=third P i j l):
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=centralConstant B ((k:ℝ)*(B+1*B^2)) ((k:ℝ)*1) M
    let E:=Real.exp (K*k/2)*((20*Real.exp 1+1)*L^2)
    let G:=factorLaw A
    let g:=frozenReference P A n 0
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    ∀ξ:V k,let y:=1+sqrt (rowEnergy ξ);
    16*L^2*β*y^6≤1→‖transform (transformedLaw (n:=n) μ X) (fun _=>1) id 1 ξ-
       transform G g id 1 ξ‖≤E*β*y^6*Real.exp (-c*rowEnergy ξ):=by
  intro h L E G g bd xb m2 m4 ξ y small
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast hn))
  have bp:0≤β:=(inv_nonneg.mpr (Nat.cast_nonneg n)).trans bb
  have jzero:∀j:Fin k,Integrable (fun _:Ω=>(0:V k) j) μ:=fun j=>integrable_const _
  have dz:∀j:Fin k,(∫_:Ω,(0:V k) j ∂μ)=0:=by simp
  have v:=signed_rows_central μ X (fun _=>0) xm measurable_const n hn r rm hp.le Bp (le_refl (1:ℝ)) mp bb bd xb
    (fun x=>by simp [sq_nonneg]) ix jzero xc dz m2 m4 ξ small
  have wz:physicalRow X (fun _=>0) 1 h=X:=by funext x;simp [physicalRow]
  have zz(x:Ω):src (fun _:Ω=>(0:V k)) (h^2) ξ x=0:=by simp [src,contourLoad]
  simp only [wz,zz,mul_zero,add_zero] at v
  let G₀:=(n:ℂ)*(∫x,(src X h ξ x)^2/2 ∂μ)
  have target:Complex.exp G₀=transform G (fun _=>1) id 1 ξ:=source_reference μ X A xi cov hn ξ
  have gram:A*A.transpose=correl P:=by ext i j;exact fac i j
  have corr:=source_cubic μ X P ix xc ti thirds hn ξ
  have sig:= (frozen_reference_facts P A n 0 (le_refl 3) kp Kp mom std sp fac).2.2.1 (1:V k) ξ
  have eG:Complex.exp G₀=Complex.exp (refQuad P univ (contour 1 ξ)):=by
    rw [target,gaussian_physical_transform,gram_symbol _ _ gram];simp [refQuad]
  have law:transform (transformedLaw (n:=n) μ X) (fun _=>1) id 1 ξ=
      (∫x,Complex.exp ((h:ℂ)*contourLoad X 1 ξ x) ∂μ)^n:=by
    rw [actual_nfold_transform μ X xm];apply congrArg (fun q:ℂ=>q^n);apply integral_congr_ae;apply ae_of_all;intro x
    apply congrArg Complex.exp;change contourLoad X 1 ξ x / (sqrt (n:ℝ):ℂ)=(h:ℂ)*contourLoad X 1 ξ x
    dsimp only [h];push_cast;ring
  rw [law,sig,←eG,←corr]
  apply v.trans
  have ss(u:V k):κ*rowEnergy u≤GaussianOrthant.bil (A*A.transpose) u u ∧
      GaussianOrthant.bil (A*A.transpose) u u≤K*rowEnergy u:=by simpa [gram,GaussianOrthant.bil,rowEnergy,mul_assoc] using sp u
  have ga:Real.exp G₀.re≤Real.exp (K*k/2)*Real.exp (-c*rowEnergy ξ):=by
    rw [←Complex.norm_exp,target]
    exact (gaussian_contour_damping A ss ξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right cl (energy_nonneg ξ)])) (Real.exp_pos _).le)
  have yp:0≤y:=by dsimp [y];positivity
  have scale:=mul_le_mul_of_nonneg_right ga (by positivity :0≤(20*Real.exp 1+1)*L^2*β*y^6)
  exact scale.trans_eq (by dsimp only [E];ring)
#print axioms actual_signed_linear_central
end SelfNormalized.EmpiricalCube
