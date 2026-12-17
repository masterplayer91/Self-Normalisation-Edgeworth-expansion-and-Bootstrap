import ActualSideFourier
import PairedOrthantRate
open MeasureTheory ProbabilityTheory Real Complex Finset Set Filter
open scoped BigOperators ENNReal Topology
noncomputable section
set_option maxHeartbeats 900000
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer

def pairTransform {k n:ℕ}{Ω:Type*}[MeasurableSpace Ω](μ:Measure Ω)(X D:Ω→V k)(ξ:V k):ℂ:=
  let h:=(sqrt (n:ℝ))⁻¹
  (transform (transformedLaw (n:=n) μ (physicalRow X D 1 h)) (fun _=>1) id 1 ξ+
  transform (transformedLaw (n:=n) μ (physicalRow X D (-1) h)) (fun _=>1) id 1 ξ)/2

theorem norm_pair_le {x y:ℂ}{U:ℝ}(a:‖x‖≤U)(b:‖y‖≤U):‖(x+y)/2‖≤U:=by
  rw [norm_div,show ‖(2:ℂ)‖=(2:ℝ) by norm_num]
  exact (div_le_iff₀ (by norm_num:(0:ℝ)<2)).mpr (((norm_add_le ..).trans (add_le_add a b)).trans_eq (by ring))

theorem actual_pair_central {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X D:Ω→V k)(xm:Measurable X)(dm:Measurable D)(r:Ω→ℝ)(rm:Measurable r)
    (A:Matrix (Fin k) (Fin k) ℝ){J B M β κ K c:ℝ}(jp:1≤J)(Bp:0≤B)(mp:0≤M)
    (cl:c≤κ/2)(n:ℕ)(hn:0<n)(bb:(n:ℝ)⁻¹≤β)
    (ix:∀j,Integrable (fun x=>X x j) μ)(ixd:∀j,Integrable (fun x=>D x j) μ)
    (xc:∀j,∫x,X x j ∂μ=0)(dc:∀j,∫x,D x j ∂μ=0)
    (xi:∀i j,Integrable (fun x=>X x i*X x j) μ)
    (cov:∀i j,(∫x,X x i*X x j ∂μ)=(A*A.transpose) i j)
    (ss:∀v:V k,κ*rowEnergy v≤GaussianOrthant.bil (A*A.transpose) v v ∧
      GaussianOrthant.bil (A*A.transpose) v v≤K*rowEnergy v):
    let h:=(sqrt (n:ℝ))⁻¹
    let L:=centralConstant B ((k:ℝ)*(B+J*B^2)) ((k:ℝ)*J) M
    let E:=Real.exp (K*k/2)*((20*Real.exp 1+1)*L^2)
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) → (∀x,‖D x‖≤J*r x^2) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) → ((n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β) →
    ∀ ξ:V k, let y:=1+sqrt (rowEnergy ξ);
      16*L^2*β*y^6≤1→‖pairTransform (n:=n) μ X D ξ-transform (ProjectedSandwich.factorLaw A) (fun _=>1) id 1 ξ‖≤
        E*β*y^6*Real.exp (-c*rowEnergy ξ):=by
  intro h L E bd xb db m2 m4 ξ y small
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr (by exact_mod_cast hn))
  have bp:0≤β:=(inv_nonneg.mpr (Nat.cast_nonneg n)).trans bb
  have e0:=energy_nonneg ξ
  let G:=(n:ℂ)*(∫x,(src X h ξ x)^2/2 ∂μ)
  have target:Complex.exp G=transform (ProjectedSandwich.factorLaw A) (fun _=>1) id 1 ξ:=source_reference μ X A xi cov hn ξ
  have pe (sg:ℝ):transform (transformedLaw (n:=n) μ (physicalRow X D sg h)) (fun _=>1) id 1 ξ=
      (∫x,Complex.exp ((h:ℂ)*contourLoad (physicalRow X D sg h) 1 ξ x) ∂μ)^n:=by
    have wm:Measurable (physicalRow X D sg h):=by unfold physicalRow;exact (xm.const_smul (sg:ℝ)).add (dm.const_smul (h:ℝ))
    rw [actual_nfold_transform μ _ wm];apply congrArg (fun q:ℂ=>q^n);apply integral_congr_ae;apply ae_of_all;intro x
    apply congrArg Complex.exp;change contourLoad (physicalRow X D sg h) 1 ξ x/(sqrt (n:ℝ):ℂ)=(h:ℂ)*contourLoad (physicalRow X D sg h) 1 ξ x
    dsimp only [h];push_cast;ring
  unfold pairTransform;change ‖(_+_)/2-_‖≤_
  rw [pe 1,pe (-1),←target]
  have v:=actual_rows_central μ X D xm dm n hn r rm hp.le Bp jp mp bb bd xb db ix ixd xc dc m2 m4 ξ small
  apply v.trans
  have ga:Real.exp G.re≤Real.exp (K*k/2)*Real.exp (-c*rowEnergy ξ):=by
    rw [←Complex.norm_exp,target]
    exact (gaussian_contour_damping A ss ξ).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right cl e0])) (Real.exp_pos _).le)
  have yp:0≤y:=by dsimp [y];positivity
  have scale:=mul_le_mul_of_nonneg_right ga (by positivity :0≤(20*Real.exp 1+1)*L^2*β*y^6)
  exact scale.trans_eq (by dsimp only [E];ring)
#print axioms actual_pair_central
end SelfNormalized.EmpiricalCube
