import TiltSourceGeometry
import PhysicalRadii
section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Real
open scoped BigOperators
namespace SelfNormalized.CutProjection
open SelfNormalized.Specification SelfNormalized.ProjectionDisk SelfNormalized.Experiments
open SelfNormalized.EndpointVariance SelfNormalized.RowCoefficient

private theorem retained_cap_scales {k:ℕ} (a t:Vec k) {l d C H K:ℝ} (d1:1≤d) (l1:1≤l)
    (c1:1≤C) (K0:0≤K) (H0:0≤H) (Hb:H≤C*sqrt l*sqrt d) (ht:∀i,|t i|≤H)
    (kc:(k:ℝ)≤C*d) (aa:(∑i,a i^2)≤(C*sqrt k*(1+H))^2)
    (small:10*K*((C*C*(1+C)+C)*C)≤sqrt d) :
    let u:=(l*d^(5/4:ℝ))⁻¹
    let q0:=10*K*u^2
    (∀i,|a i| * |t i| *q0≤1) ∧ (∀i,|t i| *q0≤1) ∧ (∀i,|t i| *q0*d≤1) := by
  intro u q0
  let x:=sqrt l
  let y:=sqrt d
  have x1:1≤x:=one_le_sqrt.mpr l1
  have y1:1≤y:=one_le_sqrt.mpr d1
  have x0:0<x:=by linarith
  have y0:0<y:=by linarith
  have d0:0<d:=by linarith
  have c0:0≤C:=by linarith
  have x2:x^2=l:=sq_sqrt (by linarith)
  have y2:y^2=d:=sq_sqrt d0.le
  let F:=C*C*(1+C)+C
  have f1:1≤F:=by unfold F;linarith [mul_nonneg (mul_nonneg c0 c0) (show 0≤1+C by linarith)]
  have f0:0≤F:=by linarith
  have r5:(d^(5/4:ℝ))^2=y^5:=by dsimp [y];rw [sqrt_eq_rpow,←rpow_mul_natCast d0.le,←rpow_mul_natCast d0.le];norm_num
  have u2:u^2=(x^4*y^5)⁻¹:=by dsimp [u];rw [inv_pow,mul_pow,r5,←x2];ring
  have qpos:0≤q0:=by dsimp [q0];positivity
  have z:=retained_contour_geometry a (0:Vec k) t c1 x1 y1 H0 (y2.symm ▸ kc) Hb ht aa (by simp; positivity)
  let T:=F*C*y^4*x^2
  have b0 : T*q0≤1:=by
    dsimp [T,q0];rw [u2]
    calc
      _=(10*K*(F*C))/(y*x^2):=by field_simp;ring
      _≤1 := (div_le_one (by positivity)).mpr (small.trans (le_mul_of_one_le_right y0.le
        (one_le_pow₀ x1)))
  have b1 (i:Fin k): |a i| * |t i|≤T:=by
    have e:=Finset.single_le_sum (f:=fun j:Fin k=>‖contour a 0 j*(t j:ℂ)‖)
      (fun j _=>norm_nonneg _) (Finset.mem_univ i)
    simpa [T,F,contour,norm_mul,Real.norm_eq_abs] using e.trans z.2
  have bd (i:Fin k): |t i| *d≤T:=by
    have g: x*y^3≤x^2*y^4:=mul_le_mul (by simpa using pow_le_pow_right₀ x1 (show 1≤2 by decide))
      (pow_le_pow_right₀ y1 (show 3≤4 by decide)) (by positivity) (by positivity)
    calc
      _ ≤ (C*x*y)*d := mul_le_mul_of_nonneg_right ((ht i).trans Hb) d0.le
      _=C*(x*y^3):=by rw [←y2];ring
      _≤C*(x^2*y^4):=mul_le_mul_of_nonneg_left g c0
      _≤F*(C*(x^2*y^4)):=le_mul_of_one_le_left (by positivity) f1
      _=T:=by dsimp [T];ring
  refine ⟨fun i=>(mul_le_mul_of_nonneg_right (b1 i) qpos).trans b0,?_,?_⟩
  · intro i
    exact (mul_le_mul_of_nonneg_right ((le_mul_of_one_le_right (abs_nonneg _) d1).trans (bd i)) qpos).trans b0
  · intro i
    calc _=(|t i| *d)*q0:=by ring
         _≤1:=(mul_le_mul_of_nonneg_right (bd i) qpos).trans b0

/-- The sample envelopes used by physical Fourier inversion, evaluated for
the manuscript cutoffs, at every real tilt and arbitrary frequency. -/
theorem retained_sampling_bands {q M C K χρ b c:ℝ} (hq:3≤q) (m0:0≤M) (c1:1≤C)
    (K0:0≤K) (b0:0<b) (c0:0≤c) (ca:2*c≤(1-χρ^2)/8) (cb:2*c*b^2≤(1-χρ^2)/8)
    (s:ℕ) (hs:2≤s) :
    ∀ᶠ d:ℝ in atTop, ∀ {p k n:ℕ} (P:RowLaw p) (I:Finset (Fin p)) (j:Fin k→Fin p)
    (sgn a ξ t:Vec k) (sym:Bool) (H:ℝ),
    let h:ℝ:=(sqrt n)⁻¹
    let B:=loadingN j sgn h
    let Q:=loadingS j h
    let V:=affineLoads Q t
    let τ:=(d*paperX n p)⁻¹
    let u:=(ell p*d^(5/4:ℝ))⁻¹
    let R:=loadedCovariance P I B n
    let Z:=exp (GaussianOrthant.bil R a a/2)
    let E:=∑i,(ξ i)^2
    let U:=sampleCapEnvelope P n I B V t a ξ τ u K b χρ
    0<n → 0<p → Function.Injective j → (∀i,j i∈I) → (∀i,sgn i*sgn i=1) →
    I.Nonempty → momentBound P q M → standardRows P →
    (sym=true → q≤4 ∧ ∀i j l, (∫x:Vec p,x i*x j*x l ∂(P:Measure _))=0) →
    tailScale n p q≤exp (1-d) → (sym=false → (wScale n p)^s≤exp (1-d)) →
    (I.card:ℝ)≤C*d → (k:ℝ)≤C*d → 0≤H → H≤C*sqrt (ell p)*sqrt d → (∀i,|t i|≤H) →
    (∑i,a i^2)≤(C*sqrt k*(1+H))^2 →
    (E≤d^2 → U ≤ Z*(2*capCost^k)*exp (-(2*c)*min E n)) ∧
      U≤Z*(2*capCost^k)*(1+E)^k*exp (-c*min E n) := by
  let F:=C*C*(1+C)+C
  let A:=1+C+F+F*C
  have C0:0≤C:=by linarith
  have f0:0≤F:=by dsimp [F];positivity
  have ca0:=mul_nonneg f0 C0
  have ca1:C≤A:=by change C≤1+C+F+F*C;linarith only [ca0,f0]
  filter_upwards [paper_ordinary_row_normalizer hq m0 (c1.trans ca1) s hs,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).eventually_ge_atTop (10*K*(F*C)),eventually_ge_atTop (1:ℝ)] with d normal cap d1
  intro p k n P I j sgn a ξ t sym H h B Q V τ u R Z E U hn hp inj mem sg hi hmo std zero tail cubic ic kc H0 Hb ht aa
  have sc (i:Fin k):|sgn i|≤1:=abs_le_of_sq_le_sq (by rw [pow_two,sg];norm_num) (by norm_num)
  have el:1≤ell p:=by dsimp [ell];linarith [log_nonneg (show 1≤(p:ℝ) by exact_mod_cast hp)]
  have z0: (∑i:Fin k,((0:Vec k) i)^2)≤d^2:=by simp;positivity
  obtain ⟨nb,_,ss,_⟩:=population_contour_budgets (n:=n) hp I j sgn sc a 0 t d1 c1 H0 kc Hb ht aa z0
  obtain ⟨r1,r2,r3⟩:=retained_cap_scales a t d1 el c1 K0 H0 Hb ht kc aa (by simpa [sqrt_eq_rpow] using cap)
  have big:=mul_le_mul_of_nonneg_right ca1 (show 0≤d by linarith)
  have ms (L:Fin k→Fin p→ℝ) : (fun i=>(((contractedSource (contour a 0) L i).re:ℂ)))=
      fun i=>(arraySource a L i:ℂ):=by rw [←real_contracted];simp
  have eb:=ss (0:Fin p→ℝ) (Or.inl rfl)
  simp only [Pi.zero_apply,add_zero] at eb
  rw [ms] at eb
  have no:=normal P I (arraySource a B) (arraySource a V) sym hn hp hi hmo std zero tail cubic
    (ic.trans big) (by simpa only [B,real_contracted] using nb) (by simpa only [V,Q,affine_selected] using eb)
  have nq:=real_loaded_quadratic P I B n a
  have mgf:(∫y,exp (cutPhase I τ (arraySource a B) (arraySource a V) y) ∂(P:Measure _))^n≤2*Z:=by
    apply no.trans_eq;rw [nq,mul_comm]
  exact sampling_envelope_bands P hn I j inj mem sgn a ξ t sg Q τ u K b χρ d c Z b0 (by linarith)
    c0 K0 (exp_pos _).le ca cb mgf r1 r2 r3
end SelfNormalized.CutProjection
end
end
