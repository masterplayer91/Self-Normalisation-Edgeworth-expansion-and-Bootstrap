import PairedTrueMoments
open MeasureTheory Real Complex
noncomputable section
namespace SelfNormalized.EmpiricalCube

def centralConstant (B H J M:ℝ):ℝ:=1+J^2*M+(J^2+J^3/6)*sqrt M+rowRemainder B H J

theorem rowRemainder_scale {B H J y:ℝ}(bp:0≤B)(jp:0≤J)(yp:1≤y):
    rowRemainder B H (J*y) ≤ rowRemainder B H J*y^4:=by
  have a:y^2≤y^4:=pow_le_pow_right₀ yp (by norm_num)
  have b:y^3≤y^4:=pow_le_pow_right₀ yp (by norm_num)
  have an:=mul_le_mul_of_nonneg_left a (by positivity :0≤J^2/2)
  have bn:=mul_le_mul_of_nonneg_left b (by positivity :0≤J^3/2+J^3*B/2+J^3*B^2/6)
  dsimp [rowRemainder];nlinarith only [an,bn]

/-- Full true central-band estimate for arbitrary bounded signed-linear and
centered quadratic marks. Fourier frequency enters only through y; no
Edgeworth conclusion, row log estimate, odd-coefficient bound or moment above
four occurs in the hypotheses. -/
theorem true_paired_central_band {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (U V:Ω→ℂ)(t:Ω→ℝ)(um:Measurable U)(vm:Measurable V)(tm:Measurable t)(n:ℕ)(np:0<n)
    {J B H M β y:ℝ}(jp:0≤J)(bp:0≤B)(hp:0≤H)(mp:0≤M)(yp:1≤y)(bn:(n:ℝ)⁻¹≤β)
    (tp:∀ᵐx ∂μ,0≤t x)(tb:∀ᵐx ∂μ,t x≤B)
    (ub:∀ᵐx ∂μ,‖U x‖≤(J*y)*t x)(vb:∀ᵐx ∂μ,‖V x‖≤(J*y)*(t x)^2)
    (re:∀ᵐx ∂μ,(U x+V x).re≤H ∧ (-U x+V x).re≤H)
    (cu:(∫x,U x ∂μ)=0)(cv:(∫x,V x ∂μ)=0)
    (m₂:(n:ℝ)*(∫x,t x^2 ∂μ)≤M)(m₄:(n:ℝ)*(∫x,t x^4 ∂μ)≤β):
    let K:=centralConstant B H J M
    let G:=(n:ℂ)*(∫x,(U x)^2/2 ∂μ)
    16*K^2*β*y^6≤1 →
    ‖((∫x,Complex.exp (U x+V x) ∂μ)^n+(∫x,Complex.exp (-U x+V x) ∂μ)^n)/2-
       Complex.exp G‖≤Real.exp G.re*((20*Real.exp 1+1)*K^2*β*y^6):=by
  intro K G sm
  let N:ℝ:=n
  have Np:0<N:=by dsimp [N];exact_mod_cast np
  have y0:0≤y:=zero_le_one.trans yp
  have βp:0≤β:=(inv_pos.mpr Np).le.trans bn
  have it: Integrable (fun x=>t x^4) μ:=(integrable_const (μ:=μ) (B^4)).mono' (tm.pow_const 4).aestronglyMeasurable
    (by filter_upwards [tp,tb] with x h b;rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg h 4)];exact pow_le_pow_left₀ h b 4)
  have cvb:Integrable V μ:=(integrable_const (μ:=μ) (J*y*B^2)).mono' vm.aestronglyMeasurable
    (by filter_upwards [tp,tb,vb] with x h b v; exact v.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h b 2) (by positivity)))
  have iU:Integrable (fun x=>U x^2) μ:=(integrable_const (μ:=μ) ((J*y*B)^2)).mono' (um.pow_const 2).aestronglyMeasurable
    (by filter_upwards [ub,tb] with x h b;rw [norm_pow];exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_mul_of_nonneg_left b (by positivity))) 2)
  let b:=∫x,V x+(U x)^2/2 ∂μ
  let k:=∫x,U x+U x*V x+(U x)^3/6 ∂μ
  let r:=rowRemainder B H (J*y)*(∫x,t x^4 ∂μ)
  have gid:G=(n:ℂ)*b:=by dsimp [G,b];rw [integral_add cvb (iU.div_const _),cv,zero_add]
  have rows:=paired_population_jet μ U V t um vm it (mul_nonneg jp y0) hp tp tb ub vb re
  have P:=rows 1 (Or.inl rfl);have Q:=rows (-1) (Or.inr rfl)
  simp only [ofReal_one,one_mul] at P;simp only [ofReal_neg,ofReal_one,neg_one_mul,←sub_eq_add_neg] at Q
  have c:=centered_row_coefficients μ U V t um vm tm (mul_nonneg jp y0) tp tb ub vb cu cv
  have rr:0≤rowRemainder B H J:=by dsimp [rowRemainder];positivity
  have Kp:1≤K:=by dsimp [K,centralConstant];linarith only [rr,mul_nonneg (sq_nonneg J) mp,mul_nonneg (by positivity :0≤J^2+J^3/6) (sqrt_nonneg M)]
  have Kb:J^2/2*M≤K:=by dsimp [K,centralConstant];nlinarith only [rr,mul_nonneg (sq_nonneg J) mp,mul_nonneg (by positivity :0≤J^2+J^3/6) (sqrt_nonneg M)]
  have Kk:(J^2+J^3/6)*sqrt M≤K:=by dsimp [K,centralConstant];linarith only [rr,mul_nonneg (sq_nonneg J) mp]
  have Kr:rowRemainder B H J≤K:=by dsimp [K,centralConstant];linarith only [mul_nonneg (sq_nonneg J) mp,mul_nonneg (by positivity :0≤J^2+J^3/6) (sqrt_nonneg M)]
  have a2:0≤∫x,t x^2 ∂μ:=integral_nonneg (fun _=>sq_nonneg _)
  have a4:0≤∫x,t x^4 ∂μ:=integral_nonneg (fun _=>by positivity)
  have rs:N*(sqrt (∫x,t x^2 ∂μ)*sqrt (∫x,t x^4 ∂μ)) ≤sqrt M*sqrt β:=by
    have m:=mul_le_mul (sqrt_le_sqrt m₂) (sqrt_le_sqrt m₄) (sqrt_nonneg _) (sqrt_nonneg M)
    rw [sqrt_mul Np.le,sqrt_mul Np.le,show sqrt N*sqrt (∫x,t x^2 ∂μ)*(sqrt N*sqrt (∫x,t x^4 ∂μ))=N*(sqrt (∫x,t x^2 ∂μ)*sqrt (∫x,t x^4 ∂μ)) by rw [←sq_sqrt Np.le] at ⊢;rw [sqrt_sq (sqrt_nonneg _)];ring] at m
    exact m
  have y23:y^2≤y^3:=pow_le_pow_right₀ yp (by norm_num)
  have yk:(J*y)^2+(J*y)^3/6≤(J^2+J^3/6)*y^3:=by nlinarith only [mul_le_mul_of_nonneg_left y23 (sq_nonneg J)]
  rw [gid]
  apply paired_moment_budget n np Kp yp bn P Q _ _ _ sm
  · have v:=mul_le_mul_of_nonneg_left c.1 Np.le
    have f:=mul_le_mul_of_nonneg_left m₂ (by positivity :0≤(J*y)^2/2)
    have g:=mul_le_mul_of_nonneg_right Kb (sq_nonneg y)
    change N*‖b‖≤_ at v
    nlinarith only [v,f,g]
  · have v:=mul_le_mul_of_nonneg_left c.2 Np.le
    have f:=mul_le_mul yk rs (mul_nonneg Np.le (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))) (by positivity)
    have g:=mul_le_mul_of_nonneg_right Kk (by positivity : 0≤sqrt β*y^3)
    change N*‖k‖≤_ at v
    dsimp [N] at *
    nlinarith only [v,f,g]
  · have f:=mul_le_mul (rowRemainder_scale bp jp yp) m₄ (mul_nonneg Np.le a4) (by positivity)
    have g:=mul_le_mul_of_nonneg_right Kr (by positivity : 0≤β*y^4)
    dsimp [N] at *
    nlinarith only [f,g]

#print axioms true_paired_central_band
end SelfNormalized.EmpiricalCube
