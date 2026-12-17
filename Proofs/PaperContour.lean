import ContourSources

noncomputable section
open Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open Specification ProjectionDisk EndpointVariance Experiments
variable {k p n :ℕ}

private theorem half_pow (D:ℝ) (hD:0≤D) (l:ℕ) : (sqrt D)^l=D^((l:ℝ)/2) := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hD]
  congr 1;ring

set_option maxHeartbeats 600000 in
/-- All geometric admissibility inputs for the marked clipped-row disk,
with the normalization based on ambient p even if only k faces are tested.
The extra assertion bounds the whole curvature multiplier, uniformly in k. -/
theorem population_contour_budgets (hp:0<p) (J:Finset (Fin p)) (j:Fin k→Fin p) (sgn:Fin k→ℝ)
    (signs:∀i,|sgn i|≤1) (a ξ t:Fin k→ℝ) {D C H:ℝ} (hD:1≤D) (hC:1≤C) (hH:0≤H)
    (kd:(k:ℝ)≤C*D) (Hb:H≤C*sqrt (ell p)*sqrt D) (ht:∀i, |t i|≤H)
    (aa:(∑i,a i^2)≤(C*sqrt k*(1+H))^2) (xi:(∑i,ξ i^2)≤D^2) :
    let z:=contour a ξ
    let h:ℝ:=(sqrt n)⁻¹
    let N:=contractedSource z (loadingN j sgn h)
    let Q:=contractedSource z (loadingT j t h)
    let d:=loadingS j h
    let L:=ell p * D^(5/2:ℝ)
    let F:=C*C*(1+C)+C
    let A:=1+C+F+F*C
    sourceMass J N ≤ A*D^(3/2:ℝ)*paperX n p ∧
    (∀src:Fin k→ℂ,(∑i,‖src i‖)≤L →
      sourceMass J (scatterSource Q (fun i l=>(d i l:ℂ)) src)≤A*D^(5/2:ℝ)*(paperX n p)^2) ∧
    (∀e:Fin p→ℝ,(e=0 ∨ ∃ i u,(u=L ∨ u= -L) ∧ e=fun l=>u*d i l) →
      sourceMass J (fun i=>(((Q i).re+e i:ℝ):ℂ))≤A*D^(5/2:ℝ)*(paperX n p)^2) ∧
    (∑i,‖z i*(t i:ℂ)‖)*((D*ell p)⁻¹)^2 ≤ F*C := by
  intro z h N Q d L F A
  let x:=sqrt (ell p)
  let y:=sqrt D
  have el:1≤ell p:=by dsimp [ell];linarith [Real.log_nonneg (show (1:ℝ)≤p by exact_mod_cast hp)]
  have ep:0<ell p:=by linarith
  have hx:1≤x:=by simpa only [sqrt_one] using sqrt_le_sqrt el
  have hy:1≤y:=by simpa only [sqrt_one] using sqrt_le_sqrt hD
  have y2:y^2=D:=Real.sq_sqrt (by linarith)
  have x2:x^2=ell p:=Real.sq_sqrt ep.le
  have x0:0≤x:=by linarith
  have y0:0≤y:=by linarith
  have f0:0≤F:=by dsimp [F];positivity
  have hh:0≤h:=inv_nonneg.mpr (sqrt_nonneg _)
  have epow3:y^3=D^(3/2:ℝ):=by simpa using half_pow D (by linarith) 3
  have epow5:y^5=D^(5/2:ℝ):=by simpa using half_pow D (by linarith) 5
  have lc:L=x^2*y^5:=by rw [x2,epow5]
  have px:paperX n p=h*x:=by dsimp [x,paperX,h];ring
  have K:=retained_contour_geometry a ξ t hC hx hy hH (y2.symm ▸ kd) Hb ht aa (y2.symm ▸ xi)
  let Z:=F*y^3*x
  let T:=F*C*y^4*x^2
  obtain ⟨sq,sb,sr⟩:=physical_source_budgets J j sgn t signs z hh (show 0≤L by rw [lc];positivity) K.1 K.2
  have af:F≤A:=by dsimp [A];nlinarith [mul_nonneg f0 (show 0≤C by linarith)]
  have ap:F*C/2+1≤A:=by dsimp [A];nlinarith [mul_nonneg f0 (show 0≤C by linarith)]
  have bds:h^2*(T/2+L)≤A*D^(5/2:ℝ)*(paperX n p)^2 := by
    rw [←epow5,lc,px]
    have yy:y^4≤y^5:=pow_le_pow_right₀ hy (by decide)
    calc _ ≤ h^2*(F*C*y^5*x^2/2+x^2*y^5) := by dsimp [T];gcongr
         _ = (F*C/2+1)*y^5*(h*x)^2 := by ring
         _ ≤ _ := by gcongr
  refine ⟨?_,(fun src sm=>(sb src sm).trans bds),(fun e he=>(sr e he).trans bds),?_⟩
  · apply sq.trans
    rw [←epow3,px]
    calc h*(F*y^3*x) = F*y^3*(h*x) := by ring
         _ ≤ _ := by gcongr
  · have le:=mul_le_mul_of_nonneg_right K.2 (sq_nonneg ((D*ell p)⁻¹))
    apply le.trans
    have D0:0<D:=by linarith
    have yy:y^4=D^2:=by nlinarith only [congrArg (fun v:ℝ=>v^2) y2]
    change F*C*y^4*x^2*((D*ell p)⁻¹)^2 ≤ _
    rw [yy,x2]
    calc F*C*D^2*ell p*((D*ell p)⁻¹)^2 = F*C*(ell p)⁻¹ := by field_simp [D0.ne',ep.ne'];ring
         _ ≤ F*C := by
           have e1 : (ell p)⁻¹ ≤ 1 := (inv_le_one₀ ep).mpr el
           simpa using mul_le_mul_of_nonneg_left e1 (mul_nonneg f0 (show 0≤C by linarith))

end SelfNormalized.CutProjection
