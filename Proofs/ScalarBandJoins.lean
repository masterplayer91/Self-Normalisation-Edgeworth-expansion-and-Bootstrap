import AdaptivePlateau
import ScalarTailInversion
noncomputable section
open MeasureTheory ProbabilityTheory Set Real Complex
open scoped BigOperators NNReal ENNReal
namespace SelfNormalized.ScalarTangent
open Experiments Specification CutProjection ProjectionDisk OperatorCylinder EndpointVariance ShiftedInversion
set_option maxHeartbeats 950000

def line (a v:ℝ):ℂ := (a:ℂ)+(v:ℂ)*Complex.I
@[simp] theorem line_re (a v:ℝ):(line a v).re=a:=by simp [line]
@[simp] theorem line_im (a v:ℝ):(line a v).im=v:=by simp [line]

theorem single_transform {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) (w X:Ω→ℝ) (a:ℝ) (v:V 1):
    transform μ w (fun y _=>X y) (fun _=>a) v=∫y,(w y:ℂ)*Complex.exp (line a (v 0)*(X y:ℂ)) ∂μ:=by
  apply integral_congr_ae;filter_upwards with y
  simp only [dot,Fin.sum_univ_one,Complex.ofReal_mul,Complex.ofReal_exp,line]
  change (w y:ℂ)*Complex.exp ((a:ℂ)*(X y:ℂ))*Complex.exp (((X y*v 0:ℝ):ℂ)*Complex.I)=_
  rw [mul_assoc,←Complex.exp_add];push_cast;congr 2;ring

theorem iid_row_transform {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f:Ω→ℝ) (n:ℕ) (z:ℂ):
    (∫y:Fin n→Ω,Complex.exp (z*((∑i,f (y i):ℝ):ℂ)) ∂Measure.pi (fun _=>μ))=
     (∫y,Complex.exp (z*(f y:ℂ)) ∂μ)^n:=by
  have e (y:Fin n→Ω): Complex.exp (z*((∑i,f (y i):ℝ):ℂ))=∏i,Complex.exp (z*(f (y i):ℂ)):=by
    rw [Complex.ofReal_sum,Finset.mul_sum,Complex.exp_sum]
  simp_rw [e]
  let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace Ω)
  have factor:=@MeasureTheory.integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>Ω) (fun _ y=>Complex.exp (z*(f y:ℂ))) ms
      (fun _=>inferInstanceAs (SigmaFinite μ))
  simpa [ms] using factor

theorem signed_difference {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (f:Ω→ℝ) (n:ℕ) (b x a:ℝ) (ap:0<a) (v:V 1):
    let z:=line a (v 0)
    transform (Measure.pi (fun _:Fin n=>μ)) (fun _=>1) (fun y _=>∑i,f (y i)) (fun _=>a) v-
    transform GaussianSymbols.normal (tangentScore b x) (fun y _=>y) (fun _=>a) v =
    (∫y,Complex.exp (z*(f y:ℂ)) ∂μ)^n - Complex.exp (z^2/2)*(1+(b:ℂ)*(z^3/6-(x:ℂ)*z^2/2)):=by
  intro z
  have nz:z≠0:=by intro h;have hh:=congrArg Complex.re h;simp [z,ap.ne'] at hh
  rw [single_transform,single_transform,score_transform b x z nz]
  simp only [Complex.ofReal_one,one_mul]
  rw [iid_row_transform]

theorem band_integral {σ c D N ε A:ℝ} (hs:0<σ) (hc:0<c)
    (he:0≤ε) (hA:0≤A) (d:ℝ→ℂ) (hm:Measurable d)
    (low:∀t,t^2≤D^2 → ‖d t‖≤ε*Real.exp (-c*t^2))
    (tail:∀t,D^2<t^2 → ‖d t‖≤A*Real.exp (-c*min (t^2) N)) :
    (sqrt (2*π)*σ)⁻¹*(∫v:V 1,‖d (v 0/σ)‖ ∂freq 1) ≤
      (ε+A*Real.exp (-(c/2)*D^2))*((sqrt (2*π))⁻¹^2*sqrt (π/(c/2)))+
        (sqrt (2*π)*σ)⁻¹*A*Real.exp (-c*N):=by
  let g:=fun v:V 1=>d (v 0/σ)
  have mg:Measurable g:=by dsimp [g];apply hm.comp;fun_prop
  have h:=frequency_bands (k:=1) (D:=D) (N:=N) hs hc he hA g mg
      (fun v ev=>by simpa only [g,energy,Fin.sum_univ_one] using low (v 0/σ) (by simpa [energy] using ev))
      (fun v ev en=>by
        simp only [energy,Fin.sum_univ_one] at ev en ⊢
        simpa only [g,min_eq_left en] using tail (v 0/σ) ev)
      (fun v ev en=>by
        simp only [energy,Fin.sum_univ_one] at ev en
        simpa only [g,min_eq_right en.le] using tail (v 0/σ) ev)
  simpa only [g,pow_one] using h
end SelfNormalized.ScalarTangent
