import ActualTiltBudget
import ShiftedLawInputs
open MeasureTheory Real Complex
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Cramer

def tiltAmp (k:ℕ)(J B M:ℝ):ℝ:=
  let C:=(k:ℝ)*(1+J*B)
  Real.exp ((Real.exp (C*B)+2)*(C^2*M))

def tiltDamp (k:ℕ)(J B b ρ:ℝ):ℝ:=
  let H:=(k:ℝ)*(1+J*B)*B
  let τ:=1-Real.exp (-2*H)*(1-ρ)
  ((1-τ^2)/(8*b^2))*min ((k:ℝ)+1)⁻¹ (b^2)

theorem tiltDamp_pos (k:ℕ){J B b ρ:ℝ}(jp:0≤J)(Bp:0≤B)(bp:0<b)(r0:0≤ρ)(r1:ρ<1):
    0<tiltDamp k J B b ρ:=by
  dsimp [tiltDamp]
  let H:=(k:ℝ)*(1+J*B)*B
  let τ:=1-Real.exp (-2*H)*(1-ρ)
  have Hp:0≤H:=by dsimp [H];positivity
  have lt:τ<1:=by dsimp [τ];linarith only [mul_pos (Real.exp_pos (-2*H)) (sub_pos.mpr r1)]
  have lo:0≤τ:=by
    dsimp [τ];apply sub_nonneg.mpr
    apply le_trans (mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr (by linarith : -2*H≤0)) (sub_nonneg.mpr r1.le));linarith
  have e0:0<1-τ^2:=by nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+τ by linarith)]
  change 0<(1-τ^2)/(8*b^2)*min ((k:ℝ)+1)⁻¹ (b^2)
  positivity

theorem actual_side_fourier {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X D:Ω→V k)(xm:Measurable X)(dm:Measurable D)(r:Ω→ℝ)(rm:Measurable r)
    (sg:ℝ)(u:|sg|=1){J B M b ρ L:ℝ}(jp:0≤J)(Bp:0≤B)(bp:0<b)(r0:0≤ρ)(r1:ρ<1)(d2:2*b≤L)
    (n:ℕ)(hn:0<n)
    (ix:∀j,Integrable (fun x=>X x j) μ)(ixd:∀j,Integrable (fun x=>D x j) μ)
    (xc:∀j,∫x,X x j ∂μ=0)(dc:∀j,∫x,D x j ∂μ=0):
    let h:=(sqrt (n:ℝ))⁻¹
    let W:=physicalRow X D sg h
    let P:=transformedLaw (n:=n) μ W
    (∀x,0≤r x ∧ h*r x≤B) → (∀x,‖X x‖≤r x) → (∀x,‖D x‖≤J*r x^2) →
    ((n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M) →
    (∀t:V k,b≤‖t‖→‖t‖≤L→‖phi μ (linLoad W t)‖≤ρ) →
    IsProbabilityMeasure P ∧ Integrable (fun x=>Real.exp (dot 1 x)) P ∧
    (∀ξ,‖transform P (fun _=>1) id 1 ξ‖≤tiltAmp k J B M) ∧
    (∀ξ,‖ξ‖≤L*sqrt n→‖transform P (fun _=>1) id 1 ξ‖≤
       tiltAmp k J B M*Real.exp (-(tiltDamp k J B b ρ)*min (rowEnergy ξ) n)):=by
  intro h W P bnd xb db mom ann
  have np:0<(n:ℝ):=by exact_mod_cast hn
  have hp:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  let f:=fun x=>h*linLoad W 1 x
  let C:=(k:ℝ)*(1+J*B)
  have cp:0≤C:=by dsimp [C];positivity
  obtain ⟨wm,fm,fb,second⟩:=physical_tilt_facts μ X D xm dm r rm sg h u hp.le jp Bp bnd xb db n mom
  have center:=physical_real_center μ X D sg h ix ixd xc dc
  have normal:=nfold_normalizer μ f fm n (ae_of_all _ fb) center second
  have tilt:=true_tilt_integral (n:=n) μ W wm (C*B) fb
  refine ⟨transformedLaw_probability μ W wm,tilt.1,fun ξ=> (transform_total P 1 ξ tilt.1).trans (tilt.2.trans_le normal),?_⟩
  intro ξ tested
  have p:=vector_row_plateau μ f W fm wm (mul_nonneg cp Bp) fb center bp d2 r0 r1 ann n hn second ξ tested
  rw [actual_nfold_transform μ W wm,physical_nfold_load]
  exact p

#print axioms actual_side_fourier
end SelfNormalized.EmpiricalCube
