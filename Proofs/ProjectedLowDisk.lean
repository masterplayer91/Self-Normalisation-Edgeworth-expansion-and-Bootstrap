import ContourNormalization
import DiskCost
noncomputable section
open Complex MeasureTheory Filter Set
open scoped BigOperators Matrix NNReal
set_option maxHeartbeats 900000
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder ShiftedInversion GaussianSymbols

/-- Low-contour error for the actual finite sample and the same explicit
signed polynomial that is tested on rectangles. Inputs on sources, radii
and curvature are scalar deterministic inequalities. -/
theorem projected_low_disk {q M A C B P₀:ℝ} (hq:3≤q) (hm:0≤M) (a1:1≤A)
    (C1:1≤C) (P0:0≤P₀) (B0:8*(P₀+3)≤B) (s:ℕ) (hs:2≤s) :
    ∀ᶠ d:ℝ in atTop, ∀ {k p n:ℕ} (m:ℕ) (P:RowLaw p) (J:Finset (Fin p)) (D F:Fin k→Fin p→ℝ)
    (U:Matrix (Fin k) (Fin k) ℝ) (fac:U*U.transpose=loadedCovariance P J D n)
    (t a ξ:Vec k) (sym:Bool) (R:ℝ≥0) (u L:ℝ) (χ:ℝ→ℝ),
    let z:=contour a ξ
    let c:=fun i=>z i*(t i:ℂ)
    let b:=contractedSource z D
    let e:=contractedSource z (affineLoads F t)
    let τ:=(d*paperX n p)⁻¹
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    0<n → 0<p → J.Nonempty → momentBound P q M → standardRows P →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤Real.exp (1-d) → (sym=false → (wScale n p)^s≤Real.exp (1-d)) →
    (J.card:ℝ)≤A*d → (k:ℝ)≤A*d → sourceMass J b ≤ A*d^(3/2:ℝ)*paperX n p →
    (∀src:Fin k→ℂ,(∑i,‖src i‖)≤L →
       sourceMass J (scatterSource e (fun i j=>(F i j:ℂ)) src)≤A*d^(5/2:ℝ)*(paperX n p)^2) →
    (∀v:Fin p→ℝ,(v=0 ∨ ∃i w,(w=L ∨ w= -L) ∧ v=fun j=>w*F i j) →
       sourceMass J (fun i=>((e i).re+v i:ℂ))≤A*d^(5/2:ℝ)*(paperX n p)^2) →
    RowCoefficient.physicalCap B d≤m → 1<(R:ℝ) → d^(1/8:ℝ)≤(R:ℝ) →
    0<u → 2*u≤1 → (R:ℝ)*u<1 → 0<L → d^(5/4:ℝ)≤L*u →
    4*(m:ℝ)≤L*((R:ℝ)*u) → Real.exp 1*((k:ℝ)+m)≤L*((R:ℝ)*u)/2 →
    Real.exp ((∑i,‖c i‖)*((R:ℝ)*u)^2/2)≤C → Real.exp ((∑i,‖c i‖)*(2*u^2))≤C →
    Measurable χ → (∀x,|x|≤1 → χ x=1) → (∀x,|χ x|≤1) → (∀x,x∉Icc (-2:ℝ) 2 → χ x=0) →
    ‖transform (μ.map (sampleCap J D (affineLoads F t) F t τ u χ)) (fun _=>1) id a ξ -
      orthantJetSymbol U (1:Vec k) t (loadedMomentTerms P J D F n m τ) z‖ ≤
     Real.exp (GaussianOrthant.bil (loadedCovariance P J D n) a a/2)*Real.exp (-P₀*d) :=by
  filter_upwards [paper_capped_transform hq hm a1 s hs,
      calibrated_capped_cost P₀ A C B P0 (by linarith) C1 B0,
      (tendsto_rpow_atTop (by norm_num :(0:ℝ)<1/8)).eventually_ge_atTop 2] with d raw cost rv2
  intro k p n m P J D F U fac t a ξ sym R u L χ z c b e τ μ hn hp hJ mom std zero tail cub
    card kd nb eb rb md hR vr hu uh δ1 hL lu mc kc gc gbc mχ χ1 χb off
  let κ:=fun v:ℝ=>χ (v/u)
  have mκ:Measurable κ:=mχ.comp (measurable_id.div_const _)
  have κ1 (v:ℝ) (hv:|v|≤u):κ v=1:= χ1 _ (by rw [abs_div,abs_of_pos hu,div_le_one hu];exact hv)
  have raw' :=raw m P J b e F c sym R u L κ hn hp hJ mom std zero tail cub card nb eb rb
    hR hu δ1 hL mc kc mκ κ1 (fun v=>χb _)
  let δ:ℝ≥0:=⟨(R:ℝ)*u,mul_nonneg R.2 hu.le⟩
  have δ0:0<δ:=mul_pos (by linarith) hu
  have proj:=loaded_orthant_symbol (n:=n) (m:=m) P J D F τ U fac t z δ0 δ1
  have normfac:=loaded_normalizing_factors P J D U fac a ξ
  let factor:=Complex.exp (gaussianQuadratic P J b n/2)
  let H:=Real.exp (GaussianOrthant.bil (loadedCovariance P J D n) a a/2)
  let M0:=2*realTiltFactor (n:=n) P J b
  let g:=Real.exp ((∑i,‖c i‖)*((R:ℝ)*u)^2/2)
  let gb:=Real.exp ((∑i,‖c i‖)*(2*u^2))
  let rv:=d^(1/8:ℝ)
  let t1:=((R:ℝ)⁻¹)^(m+1)/(1-(R:ℝ)⁻¹)
  let t2:=2*(rv⁻¹)^(m+1)/(1-rv⁻¹)
  let qnum:=(sourceMarkSum (fun src=>∑j∈Finset.range (m+1),markedRowCoefficient μ
        (rowTotal (n:=n) (complexLinear J b τ))
        (fun x=>rowTotal (complexSquares J e τ) x-gaussianQuadratic P J b n/2 +
           ∑i,src i*(loadedSc J F τ i x:ℂ)) j) m (curvatureMultiCoeff c δ))
  let obs:=∫x,Complex.exp (tiltPhase P J b e τ x)*physicalCap c u κ
        (fun i=>realMarkTotal J (F i) τ x) ∂μ
  have direct:‖obs-qnum‖≤(g*t1)*M0 + (gb+2*g)*Real.exp (-L*u/2)*(2*k*M0) + 2*(g*t2) :=by
    simpa only [obs,qnum,g,t1,M0,gb,rv,t2,H,factor,δ,NNReal.coe_mk,τ,μ,κ,loadedSc,tiltPhase,
      mul_div_assoc] using raw'
  have Hscale:‖factor‖*M0=2*H:=by
    calc _ = 2*(‖factor‖ * realTiltFactor (n:=n) P J b) := by unfold M0;ring
         _ = 2*H := by rw [normfac.1]
  have pr:orthantJetSymbol U 1 t (loadedMomentTerms P J D F n m τ) z = factor*qnum:=proj
  have nr:1<(R:ℝ) :=hR
  have v1:1<rv :=by dsimp [rv];linarith only [rv2]
  have t2pos:0≤t2:=by
    unfold t2
    have rv0:0<rv:=by linarith only [v1]
    have iv:rv⁻¹<1:=(inv_lt_one₀ rv0).mpr v1
    exact div_nonneg (mul_nonneg (by norm_num) (pow_nonneg (inv_nonneg.mpr rv0.le) _)) (by linarith only [iv])
  have nf:‖factor‖≤H:=normfac.2
  have ult:=cost k m rv R (L*u) g gb kd md rfl vr lu (Real.exp_pos _).le gc (Real.exp_pos _).le gbc
  have scalar: ‖factor‖*((g*t1)*M0 + (gb+2*g)*Real.exp (-L*u/2)*(2*k*M0) +2*(g*t2))
       ≤ H*Real.exp (-P₀*d) :=by
    calc _ = H*(2*g*t1+4*k*(gb+2*g)*Real.exp (-L*u/2)) + ‖factor‖*(2*g*t2) := by
                 linear_combination (g*t1 + 2*k*(gb+2*g)*Real.exp (-L*u/2))*Hscale
         _ ≤ H*(2*g*t1+4*k*(gb+2*g)*Real.exp (-L*u/2) + 2*g*t2) :=by
               have pos:0≤g:=(Real.exp_pos _).le
               have le:=mul_le_mul_of_nonneg_right nf (show 0≤2*g*t2 by positivity)
               linarith only [le]
         _ ≤ _ :=mul_le_mul_of_nonneg_left (by simpa only [t1,t2,neg_mul] using ult) (Real.exp_pos _).le
  rw [sampleCap_eq_cappedObservation J D (affineLoads F t) F τ u hu t χ off,
    capped_array_transform P J D (affineLoads F t) F τ t a ξ uh κ mκ,pr]
  change ‖factor*obs-factor*qnum‖ ≤ _
  rw [←mul_sub,norm_mul]
  exact (mul_le_mul_of_nonneg_left direct (norm_nonneg _)).trans scalar
end SelfNormalized.CutProjection
