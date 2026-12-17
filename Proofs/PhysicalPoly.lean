import MarkedPolyBound
noncomputable section
open Complex MeasureTheory Filter Set Real
open scoped BigOperators Matrix NNReal
set_option maxHeartbeats 900000
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder ShiftedInversion GaussianSymbols RowCoefficient EndpointVariance

/-- The Gaussian-factor-free polygon is uniformly bounded throughout the
physical complex contour tube. The envelope remains bounded independently
of k,p,n,d. It is derived by Cauchy estimates on the square-source ball. -/
theorem retained_poly_envelope {q M C B:ℝ} (hq:3≤q) (hm:0≤M) (C1:1≤C) (B0:0<B) (s:ℕ) (hs:2≤s) :
    ∀ᶠ d:ℝ in atTop, ∀ {k p n:ℕ} (P:RowLaw p) (J:Finset (Fin p))
    (j:Fin k→Fin p) (sgn:Vec k) (t a ξ:Vec k) (U:Matrix (Fin k) (Fin k) ℝ) (sym:Bool) (H:ℝ),
    let h:ℝ:=(sqrt n)⁻¹
    let D:=loadingN j sgn h
    let F:=loadingS j h
    let R:=loadedCovariance P J D n
    let m:=RowCoefficient.physicalCap B d
    let τ:=(d*paperX n p)⁻¹
    0<n → 0<p → J.Nonempty → momentBound P q M → standardRows P →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤Real.exp (1-d) → (sym=false → (wScale n p)^s≤Real.exp (1-d)) →
    (J.card:ℝ)≤C*d → (k:ℝ)≤C*d → (∀i,|sgn i|≤1) → U*U.transpose=R →
    0≤H → H≤C*sqrt (ell p)*sqrt d → (∀i,|t i|≤H) →
    (∑i,a i^2)≤(C*sqrt k*(1+H))^2 → (∑i,ξ i^2)≤d^2 →
    ‖applySource (contour a ξ) (jetPoly (1:Vec k) t (loadedMomentTerms P J D F n m τ))‖ ≤
      8*Real.exp ((C*C*(1+C)+C)*C) :=by
  let F0:=C*C*(1+C)+C
  let A:=1+C+F0+F0*C
  have c0:0≤C:=by linarith
  have f0:0≤F0:=by unfold F0;positivity
  have ac:C≤A:=by unfold A;linarith only [f0,mul_nonneg f0 c0]
  have a1:=C1.trans ac
  filter_upwards [row_poly_envelope (q:=q) (M:=M) (A:=A) hq hm a1 s hs,
    retained_disk_radii B0 C1,eventually_ge_atTop (1:ℝ)] with d work rates d1
  intro k p n P J j sgn t a ξ U sym H h D F R m τ hn hp nonempt mom std zero tail cubic jc kd signs fac hH HB ht aa xx
  let u:=(ell p*d^(5/4:ℝ))⁻¹
  let rad:=d^(1/4:ℝ)
  let L:=ell p*d^(5/2:ℝ)
  let z:=contour a ξ
  let c:=fun i=>z i*(t i:ℂ)
  let b:=contractedSource z D
  let ss:=contractedSource z (affineLoads F t)
  have el:1≤ell p:=by dsimp [ell];linarith [Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  obtain ⟨r2,rv,u0,u4,δ1,L0,lu,mc,kc,δv⟩:=rates k (ell p) el kd
  obtain ⟨nb,eb,_,mark⟩ :=population_contour_budgets (n:=n) hp J j sgn signs a ξ t d1 C1 hH kd HB ht aa xx
  have ru:0<rad*u:=mul_pos (by change 0<d^(1/4:ℝ);linarith only [r2]) u0
  let δ:ℝ≥0:=⟨rad*u,ru.le⟩
  have dpos:0<δ:=ru
  have big:=mul_le_mul_of_nonneg_right ac (by linarith only [d1]:0≤d)
  have was:=work m P J b ss (fun i l=>(F i l:ℂ)) c sym δ L hn hp nonempt mom std zero tail cubic
     (jc.trans big) nb (by simpa only [ss,F,affine_selected] using eb) dpos L0 kc
  have lid := loaded_orthant_symbol (n:=n) (m:=m) P J D F τ U fac t z dpos δ1
  have gf: symbolGen U z=Complex.exp (gaussianQuadratic P J b n/2):=by
    rw [gram_symbol _ _ fac,←load_gaussian]
  have hsym:=jetPoly_symbol U (1:Vec k) t (loadedMomentTerms P J D F n m τ) z
  rw [hsym,gf] at lid
  have actual:=(mul_left_cancel₀ (Complex.exp_ne_zero _) lid)
  have vco (i:Fin k) (x:Fin n→Vec p):(loadedSc J F τ i x:ℂ)=rowTotal (complexSquares J (fun l=>(F i l:ℂ)) τ) x:=by
    simp [loadedSc,realMarkTotal,rowTotal,realSquares,complexSquares,Complex.ofReal_sum,Complex.ofReal_pow]
  change ‖applySource z (jetPoly 1 t (loadedMomentTerms P J D F n m τ))‖≤_
  rw [actual]
  have bound : (∑i,‖c i‖)*(δ:ℝ)^2≤F0*C:=by
    rw [show (δ:ℝ)=(d*ell p)⁻¹ from δv]
    exact mark
  have eo:Real.exp ((∑i,‖c i‖)*(δ:ℝ)^2/2)≤Real.exp (F0*C) :=Real.exp_le_exp.mpr
    ((div_le_div_of_nonneg_right bound (by norm_num)).trans (half_le_self (mul_nonneg f0 c0)))
  apply le_trans _ (show 2*(Real.exp ((∑i,‖c i‖)*(δ:ℝ)^2/2)*4)≤8*Real.exp (F0*C) from by linarith only [eo])
  simpa only [vco,τ,ss,b,c,L,δ,rad,u,m,z,D,F,NNReal.coe_mk] using was
end SelfNormalized.CutProjection
