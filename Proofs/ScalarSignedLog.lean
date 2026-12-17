import AdaptiveLog
noncomputable section
open Complex MeasureTheory Metric Real
open scoped BigOperators NNReal
namespace SelfNormalized.CutProjection
open Specification Experiments ProjectionDisk OperatorCylinder EndpointVariance
set_option maxHeartbeats 800000

theorem signed_scalar_raw {p} (P:RowLaw p) (i:Fin p) (a b:ℂ) {q M:ℝ} (hq:3≤q)
    (mom:momentBound P q M) (std:standardRows P) :
    let w:=averagedCoeffs (P:Measure (Vec p)) (linearForm {i} (fun _=>a)) (squareForm {i} (fun _=>b))
    let γ:=(∫ x:Vec p,(x i)^3 ∂(P:Measure _))
    w 0+w 1+w 2 = a^2/2+(a*b+a^3/6)*(γ:ℂ) :=by
  intro w γ
  let μ:=(P:Measure (Vec p))
  let f:=fun x:Vec p=>(x i:ℂ)
  have it (j:ℕ) (j3:j≤3):Integrable (fun x:Vec p=>(x i)^j) μ:=by
    apply ((integrable_const (μ:=μ) (1:ℝ)).add (mom i).1).mono' ((measurable_pi_apply i).pow_const _).aestronglyMeasurable
    filter_upwards with x
    change ‖(x i)^j‖≤1+|x i|^q
    rw [Real.norm_eq_abs,abs_pow]
    by_cases h:1≤|x i|
    · have v:=rpow_le_rpow_of_exponent_le h ((by exact_mod_cast j3:(j:ℝ)≤3).trans hq)
      rw [rpow_natCast] at v;linarith
    · linarith [pow_le_one₀ (abs_nonneg _) (le_of_not_ge h) (n:=j),rpow_nonneg (abs_nonneg (x i)) q]
  have f1:Integrable f μ:=by simpa [f] using (it 1 (by decide)).ofReal (𝕜:=ℂ)
  have f3:Integrable (fun x:Vec p=>f x^3) μ:=by simpa [f] using (it 3 (by decide)).ofReal (𝕜:=ℂ)
  have i1:(∫x,f x ∂μ)=0:=by unfold f;rw [integral_complex_ofReal,(std i).1];simp
  have i3:(∫x,f x^3 ∂μ)=(γ:ℂ):=by simp [f,γ,μ,←Complex.ofReal_pow,integral_complex_ofReal]
  have raw:=raw_projection_matching P {i} (fun _=>a) (fun _=>b) hq mom std
  have z:w 0=0:=raw.1
  have y:w 1=a^2/2:=by simpa only [Finset.sum_singleton,(std i).2,Complex.ofReal_one,mul_one,pow_two] using raw.2.1
  have t:w 2=(a*b+a^3/6)*(γ:ℂ):=by
    change (∫x,rowCoeffs (linearForm {i} (fun _=>a) x) (squareForm {i} (fun _=>b) x) 2 ∂μ)=_
    have pt (x:Vec p):rowCoeffs (linearForm {i} (fun _=>a) x) (squareForm {i} (fun _=>b) x) 2 =
        (a*b+a^3/6)*(f x)^3-a*b*(f x):=by simp [rowCoeffs,linearForm,squareForm,f];ring
    simp_rw [pt]
    rw [integral_sub (f3.const_mul _) (f1.const_mul _),integral_const_mul,integral_const_mul,i1,i3];ring
  rw [z,y,t];ring

/-- Actual adaptive self-normalized linearized row. Its signed cubic is
the skewness of the original scalar and all constants are uniform in
the imaginary frequency. -/
theorem scalar_signed_log {p} (P:RowLaw p) (i:Fin p) {q M τ r h x:ℝ} (z:ℂ)
    (hq:3≤q) (q4:q≤4) (mom:momentBound P q M) (std:standardRows P)
    (τ1:1≤τ) (r0:0<r) (h1:1≤h) (x0:0≤x) (xh:x≤h) (zh:|z.re|≤h) (hτ:r*h*τ=1) :
    let Y:=1+|z.im|/h
    let γ:=∫y:Vec p,(y i)^3 ∂(P:Measure _)
    let G:=(z*(r:ℂ))^2/2 + ((z*(r:ℂ))^3/6 - (x:ℂ)*z^2*(r:ℂ)^3/2)*(γ:ℂ)
    let D:=(24+136*Real.exp 2/24)*((1+M)*Y^8*τ^(-q))
    let W:Vec p→ℝ:=fun y=>truncate τ (y i)-x*r/2*((truncate τ (y i))^2-1)
    ‖G‖+D≤1/2 →
    (∫y,Complex.exp (z*(r:ℂ)*(W y:ℂ)) ∂(P:Measure (Vec p)))≠0 ∧
      ‖Complex.log (∫y,Complex.exp (z*(r:ℂ)*(W y:ℂ)) ∂(P:Measure (Vec p)))-G‖≤D+(‖G‖+D)^2 :=by
  intro Y γ G D W cost
  let a:ℂ:=z*(r:ℂ)
  let b:ℂ:= -(x:ℂ)*z*(r:ℂ)^2/2
  let E:=r*h*Y
  have y1:1≤Y:=by dsimp [Y];linarith [div_nonneg (abs_nonneg z.im) (by linarith only [h1] :0≤h)]
  have y0:0≤Y:=by linarith
  have h0:0≤h:=by linarith
  have τ0:0<τ:=by linarith
  have e0:0≤E:=by dsimp [E];positivity
  have one:E*τ=Y:=by dsimp [E];linear_combination Y*hτ
  have z0:‖z‖≤h*Y:=(Complex.norm_le_abs_re_add_abs_im z).trans (by
    have yh:h*Y=h+|z.im|:=by dsimp [Y];field_simp [show h≠0 by linarith only [h1]]
    rw [yh];linarith only [zh])
  have sa:sourceMass {i} (fun _=>a)≤E:=by
    simp [sourceMass,a,E,abs_of_pos r0,norm_mul];nlinarith only [mul_le_mul_of_nonneg_right z0 r0.le]
  have sb:2*sourceMass {i} (fun _=>b)≤E^2:=by
    simp only [sourceMass,Finset.sum_singleton,b,norm_div,norm_mul,norm_neg,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg x0,abs_of_pos r0]
    norm_num;unfold E
    have hx':x≤h*Y:=xh.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left y1 h0)
    have quad:=mul_le_mul hx' z0 (norm_nonneg _) (mul_nonneg h0 y0)
    calc _ = x*‖z‖*r^2 :=by ring
         _ ≤ (h*Y*(h*Y))*r^2 :=mul_le_mul_of_nonneg_right quad (sq_nonneg r)
         _ = _ :=by ring
  let U:=fun y:Vec p=>complexLinear {i} (fun _=>a) τ y+complexSquares {i} (fun _=>b) τ y
  have expr (y:Vec p):U y=z*(r:ℂ)*(W y:ℂ):=by simp [U,complexLinear,complexSquares,W,a,b];ring
  have wr (y:Vec p):|W y|≤2*τ:=by
    let v:=truncate τ (y i)
    have vt:|v|≤τ:=by unfold v truncate;split_ifs with h <;> simp [h,τ0.le]
    have tv:v^2≤τ^2:=by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) vt 2
    have vm:|v^2-1|≤τ^2:=abs_le.mpr ⟨by nlinarith only [τ1,sq_nonneg (τ-1),sq_nonneg v],by linarith⟩
    have xr:x*r*τ≤1:=by nlinarith only [mul_le_mul_of_nonneg_right xh (mul_nonneg r0.le τ0.le),hτ]
    have sub:|v-x*r/2*(v^2-1)|≤|v|+|x*r/2*(v^2-1)|:=by simpa only [Real.norm_eq_abs] using norm_sub_le v (x*r/2*(v^2-1))
    rw [abs_mul,abs_of_nonneg (by positivity:0≤x*r/2)] at sub
    change |v-x*r/2*(v^2-1)|≤_
    have nr:x*r/2*|v^2-1|≤τ:=by
      calc _ ≤ x*r/2*τ^2:=mul_le_mul_of_nonneg_left vm (by positivity)
           _ = (x*r*τ)*τ/2 :=by ring
           _ ≤ 1*τ/2 :=div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right xr τ0.le) (by norm_num)
           _ ≤ τ:=by linarith only [τ0]
    exact sub.trans ((add_le_add vt nr).trans_eq (by ring))
  have u2 (y:Vec p):(U y).re≤2:=by
    rw [expr];simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_im,mul_zero,sub_zero,zero_mul]
    have zt:=mul_le_mul zh (wr y) (abs_nonneg _) h0
    have ub:=le_abs_self (z.re*W y)
    rw [abs_mul] at ub
    nlinarith only [mul_le_mul_of_nonneg_right (ub.trans zt) r0.le,hτ]
  have sg:=signed_scalar_raw P i a b hq mom std
  have eq:(a^2/2+(a*b+a^3/6)*(γ:ℂ))=G:=by dsimp [a,b,G];ring
  have raw:=adaptive_log_control P {i} (Finset.singleton_nonempty _) (fun _=>a) (fun _=>b)
    τ1 hq q4 mom y1 e0 one.le sa sb (show (0:ℝ)≤2 by norm_num) u2
  let w:=averagedCoeffs (P:Measure (Vec p)) (linearForm {i} (fun _=>a)) (squareForm {i} (fun _=>b))
  have g:w 0+w 1+w 2=G:=sg.trans eq
  simp only [Finset.card_singleton,Nat.cast_one,one_mul] at raw
  change ‖w 0+w 1+w 2‖+D≤1/2 → (∫x,Complex.exp (U x) ∂(P:Measure (Vec p)))≠0 ∧
     ‖Complex.log (∫x,Complex.exp (U x) ∂(P:Measure (Vec p)))-(w 0+w 1+w 2)‖≤D+(‖w 0+w 1+w 2‖+D)^2 at raw
  rw [g] at raw
  simpa only [expr] using raw cost
end SelfNormalized.CutProjection
