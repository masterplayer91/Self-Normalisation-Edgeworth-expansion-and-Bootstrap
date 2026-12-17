import ProjectedLowDisk
import PhysicalRadii
import PaperContour
noncomputable section
open Complex MeasureTheory Filter Set Real
open scoped BigOperators Matrix NNReal
set_option maxHeartbeats 800000
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder ShiftedInversion GaussianSymbols RowCoefficient
open EndpointVariance

theorem affine_selected {k p} (j:Fin k→Fin p) (t:Vec k) (h:ℝ):
    affineLoads (loadingS j h) t=loadingT j t h:=by
  funext i l
  simp only [affineLoads,loadingS,loadingT,coordinateLoad]
  split_ifs <;> ring

/-- The physical capped low-frequency disk for an arbitrary signed, retained
coordinate projection. All probabilistic and analytic disk/source hypotheses
have been discharged under the original iid polynomial moments. -/
theorem retained_sample_low_disk {q M C B P₀:ℝ} (hq:3≤q) (hm:0≤M)
    (C1:1≤C) (P0:0≤P₀) (B0:8*(P₀+3)≤B) (s:ℕ) (hs:2≤s) :
    ∀ᶠ d:ℝ in atTop, ∀ {k p n:ℕ} (P:RowLaw p) (J:Finset (Fin p))
    (j:Fin k→Fin p) (sgn:Vec k) (t a ξ:Vec k) (U:Matrix (Fin k) (Fin k) ℝ) (sym:Bool) (χ:ℝ→ℝ) (H:ℝ),
    let h:ℝ:=(sqrt n)⁻¹
    let D:=loadingN j sgn h
    let F:=loadingS j h
    let R:=loadedCovariance P J D n
    let u:=(ell p*d^(5/4:ℝ))⁻¹
    let m:=RowCoefficient.physicalCap B d
    let τ:=(d*paperX n p)⁻¹
    let μ:=Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))
    0<n → 0<p → J.Nonempty → momentBound P q M → standardRows P →
    (sym=true → q≤4 ∧ ∀ i j l,(∫ x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤Real.exp (1-d) → (sym=false → (wScale n p)^s≤Real.exp (1-d)) →
    (J.card:ℝ)≤C*d → (k:ℝ)≤C*d → (∀i,|sgn i|≤1) → U*U.transpose=R →
    0≤H → H≤C*sqrt (ell p)*sqrt d → (∀i,|t i|≤H) →
    (∑i,a i^2)≤(C*sqrt k*(1+H))^2 → (∑i,ξ i^2)≤d^2 →
    Measurable χ → (∀x,|x|≤1 → χ x=1) → (∀x,|χ x|≤1) → (∀x,x∉Icc (-2:ℝ) 2 → χ x=0) →
    ‖transform (μ.map (sampleCap J D (loadingT j t h) F t τ u χ)) (fun _=>1) id a ξ -
      orthantJetSymbol U (1:Vec k) t (loadedMomentTerms P J D F n m τ) (contour a ξ)‖ ≤
     Real.exp (GaussianOrthant.bil R a a/2)*Real.exp (-P₀*d) :=by
  let F0:=C*C*(1+C)+C
  let A:=1+C+F0+F0*C
  let Hb:ℝ:=Real.exp (2*F0*C)
  have c0:0≤C:=by linarith
  have f0:0≤F0:=by unfold F0;positivity
  have ac:C≤A:=by unfold A;linarith only [f0,mul_nonneg f0 c0]
  have a1:1≤A:=C1.trans ac
  have hc:1≤Hb:=Real.one_le_exp (by positivity)
  have b0:0<B:=by linarith
  filter_upwards [projected_low_disk (q:=q) (M:=M) (A:=A) (C:=Hb) hq hm a1 hc P0 B0 s hs,
    retained_disk_radii b0 C1,eventually_ge_atTop (1:ℝ)] with d work rates d1
  intro k p n P J j sgn t a ξ U sym χ H h D F R u m τ μ hn hp nonempt mom std zero tail cubic jc kd signs fac hH HB ht aa xx mχ χ1 χb off
  let rad:ℝ≥0:=⟨d^(1/4:ℝ),rpow_nonneg (by linarith) _⟩
  let L:=ell p*d^(5/2:ℝ)
  let z:=contour a ξ
  let c:=fun i=>z i*(t i:ℂ)
  have el:1≤ell p:=by dsimp [ell];linarith [Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  obtain ⟨r2,rv,u0,u4,δ1,L0,lu,mc,kc,δ⟩:=rates k (ell p) el kd
  obtain ⟨nb,eb,rb,mark⟩ := population_contour_budgets (n:=n) hp J j sgn signs a ξ t d1 C1 hH kd HB ht aa xx
  have source (v:Fin p→ℝ) (he:v=0 ∨ ∃i w,(w=L ∨ w= -L) ∧ v=fun l=>w*F i l):
      sourceMass J (fun i=>((contractedSource z (affineLoads F t) i).re+v i:ℂ))≤A*d^(5/2:ℝ)*(paperX n p)^2 :=by
    simpa only [F,affine_selected,Complex.ofReal_add] using rb v he
  let N:=∑i,‖c i‖
  have N0:0≤N:=Finset.sum_nonneg fun _ _=>norm_nonneg _
  have curve:N*((rad:ℝ)*u)^2≤F0*C:=by rw [show (rad:ℝ)*u=(d*ell p)⁻¹ from δ];exact mark
  have uδ:u≤(rad:ℝ)*u:=by
    have r:1≤(rad:ℝ):=(by linarith only [r2]:1≤d^(1/4:ℝ))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right r (show 0≤u from u0.le)
  have gu: Real.exp (N*((rad:ℝ)*u)^2/2)≤Hb:=by
    apply Real.exp_le_exp.mpr
    have fc:0≤F0*C:=mul_nonneg f0 c0
    calc _ ≤ F0*C/2 := div_le_div_of_nonneg_right curve (by norm_num)
         _ ≤ F0*C := half_le_self fc
         _ ≤ F0*C+F0*C := le_add_of_nonneg_right fc
         _ = _ :=by ring
  have bu: Real.exp (N*(2*u^2))≤Hb:=by
    apply Real.exp_le_exp.mpr
    have su:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ u0.le uδ 2) N0
    calc _ = 2*(N*u^2) :=by ring
         _ ≤ 2*(F0*C) :=mul_le_mul_of_nonneg_left (su.trans curve) (by norm_num)
         _ = _ :=by ring
  have big:=mul_le_mul_of_nonneg_right ac (by linarith only [d1]:0≤d)
  have out:=work m P J D F U fac t a ξ sym rad u L χ hn hp nonempt mom std zero tail cubic
      (jc.trans big) (kd.trans big) nb (by simpa only [F,affine_selected] using eb) source (Nat.le_refl _)
      (by change 1<d^(1/4:ℝ);linarith only [r2]) rv u0 (by linarith only [u4,u0])
      δ1 L0 lu mc kc gu bu mχ χ1 χb off
  simpa only [F,affine_selected] using out
end SelfNormalized.CutProjection
