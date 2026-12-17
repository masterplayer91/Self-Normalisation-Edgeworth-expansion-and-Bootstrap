import WhiteTube
noncomputable section
open Complex MeasureTheory Filter Set Real
open scoped BigOperators Matrix NNReal
set_option maxHeartbeats 900000
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder ShiftedInversion GaussianSymbols RowCoefficient EndpointVariance

/-- All four low-frequency hypotheses of the signed physical inversion
comparison in their original whitened coordinates, including the unit
polydisk. Only the original marginal moments and geometric inputs appear. -/
theorem retained_low_bands {q M C B E κ:ℝ} (hq:3≤q) (hm:0≤M) (C1:1≤C) (E0:0≤E)
    (B0:8*(2*E+3)≤B) (hκ:0<κ) (s:ℕ) (hs:2≤s) :
    ∀ᶠ d:ℝ in atTop, ∀ {k p n:ℕ} (P:RowLaw p) (J:Finset (Fin p))
    (j:Fin k→Fin p) (sgn:Vec k) (t:Vec k) (A L:Matrix (Fin k) (Fin k) ℝ) (sym:Bool) (χ:ℝ→ℝ) (H w σ:ℝ),
    let h:ℝ:=(sqrt n)⁻¹
    let D:=loadingN j sgn h
    let F:=loadingS j h
    let R:=loadedCovariance P J D n
    let u:=(ell p*d^(5/4:ℝ))⁻¹
    let m:=RowCoefficient.physicalCap B d
    let τ:=(d*paperX n p)⁻¹
    let μ:=(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).map (sampleCap J D (affineLoads F t) F t τ u χ)
    let cs:=loadedMomentTerms P J D F n m τ
    let sig:=fun z:Plane k=>applySource z (canonicalJet L (1:Vec k) t cs)
    let rad:=2*((κ⁻¹/κ)*((k:ℝ)*(H+w)^2)+(k:ℝ))
    let C':=tubeConstant C κ
    let P0:=8*Real.exp ((C'*C'*(1+C')+C')*C')
    let ε:=Real.exp (-E*d)
    0<n → 0<p → 0<k → J.Nonempty → momentBound P q M → standardRows P →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤Real.exp (1-d) → (sym=false → (wScale n p)^s≤Real.exp (1-d)) →
    (J.card:ℝ)≤C*d → (k:ℝ)≤C*d → (∀i,|sgn i|≤1) → A*A.transpose=R → L*A=1 → A*L=1 →
    (∀v:Vec k,κ*(∑i,(v i)^2)≤GaussianOrthant.bil R v v) →
    0≤H → H≤C*sqrt (ell p)*sqrt d → (∀i,|t i|≤H) → 0≤w → w≤1 →
    Measurable χ → (∀x,|x|≤1 → χ x=1) → (∀x,|χ x|≤1) → (∀x,x∉Icc (-2:ℝ) 2 → χ x=0) →
    (∀z:Plane k,(∀i,‖z i‖≤1) → ‖sig z‖≤P0) ∧
    ∀a:Vec k,(∑i,(a i)^2)≤rad →
      (∀v:Vec k, energy σ v≤d^2 → ‖transform μ (fun _=>1) id a (σ⁻¹ • v)-
        orthantJetSymbol A (1:Vec k) t cs (contour a (σ⁻¹ • v))‖≤Real.exp (GaussianOrthant.bil R a a/2)*ε^2) ∧
      (∀v:Vec k, energy σ v≤d^2 → ‖sig (whiteZ A a (σ⁻¹ • v))‖≤P0) ∧
      (∀v:Vec k,(∑i,(v i)^2)=1 → ∀z:ℂ,‖z‖=1 →
        ‖sig (fun i=>(whiteReal A a i:ℂ)+((whiteReal A v i:ℂ)*Complex.I)*z)‖≤P0) :=by
  let C':=tubeConstant C κ
  have CC:C≤C':=by unfold C' tubeConstant;linarith only [sq_nonneg (1+κ⁻¹)]
  have c1:1≤C':=C1.trans CC
  have P1:0≤2*E:=by linarith
  have Bpos:0<B:=by linarith
  filter_upwards [retained_poly_envelope hq hm c1 Bpos s hs,
    retained_sample_low_disk hq hm c1 P1 B0 s hs,eventually_ge_atTop (max (C/κ) 1)] with d pl loc dmax
  intro k p n P J j sgn t A L sym χ H w σ h D F R u m τ μ cs sig rad T0 P0 ε hn hp hk nJ
    mom std zero tail cubic jc kc signs fac inv ab lo H0 Hb ht w0 w1 mχ χ1 χb off
  have d1:1≤d:=(le_max_right _ _).trans dmax
  have d0:0≤d:=by linarith
  have kd:(k:ℝ)/κ≤d^2:=by
    apply (div_le_div_of_nonneg_right kc hκ.le).trans
    rw [show C*d/κ=C/κ*d by ring,pow_two]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans dmax) d0
  have b:=mul_le_mul_of_nonneg_right CC d0
  have Hb':H≤C'*sqrt (ell p)*sqrt d:=Hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right CC (sqrt_nonneg _)) (sqrt_nonneg _))
  have allpoly (a ξ:Vec k) :=pl P J j sgn t a ξ A sym H hn hp nJ mom std zero tail cubic
    (jc.trans b) (kc.trans b) signs fac H0 Hb' ht
  obtain ⟨unit,freq⟩:=white_tube (σ:=σ) hk A L R inv ab fac hκ H0 w0 w1 C1 d1 kd lo (jetPoly 1 t cs) allpoly
  refine ⟨unit,?_⟩
  intro a ha
  refine ⟨?_,freq a ha⟩
  intro v hv
  have ξ2:(∑i,((σ⁻¹ • v) i)^2)=energy σ v:=by simp [energy,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  have ah:=ha.trans (tube_tilt_budget hk H0 w0 w1 hκ C1).1
  have raw:=loc P J j sgn t a (σ⁻¹ • v) A sym χ H hn hp nJ mom std zero tail cubic (jc.trans b) (kc.trans b)
    signs fac H0 Hb' ht ah (ξ2.trans_le hv) mχ χ1 χb off
  have eps:Real.exp (-(2*E)*d)=ε^2:=by unfold ε;rw [pow_two,←Real.exp_add];congr 1;ring
  simpa only [μ,F,affine_selected,eps] using raw
end SelfNormalized.CutProjection
