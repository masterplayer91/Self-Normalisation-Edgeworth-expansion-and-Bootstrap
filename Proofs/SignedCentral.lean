import QuadraticRowLoads
import PairedSourceLaw
open MeasureTheory Real Complex
noncomputable section
namespace SelfNormalized.EmpiricalCube
open ShiftedInversion Finset Cramer

/-- Explicit central-frequency budget. The small parameter is β at least
1/n and in applications equals n⁻¹(1+E‖X‖⁴). The odd cubic coefficient
may be as large as sqrt β. -/
theorem signed_moment_budget {mpv b k:ℂ} {r β K y:ℝ} (n:ℕ)(np:0<n)
    (kp:1≤K)(yp:1≤y)(bn:(n:ℝ)⁻¹≤β)
    (p:‖mpv-(1+b+k)‖≤r)
    (be:(n:ℝ)*‖b‖≤K*y^2)(ko:(n:ℝ)*‖k‖≤K*sqrt β*y^3)
    (re:(n:ℝ)*r≤K*β*y^4)(sm:16*K^2*β*y^6≤1) :
    ‖mpv^n-Complex.exp ((n:ℂ)*b)*(1+(n:ℂ)*k)‖≤
      Real.exp ((n:ℂ)*b).re * ((20*Real.exp 1+1)*K^2*β*y^6):=by
  let D:=‖b‖+‖k‖+r
  let N:ℝ:=n
  have Np:0<N:=by dsimp [N];exact_mod_cast np
  have βp:0≤β:=(inv_pos.mpr Np).le.trans bn
  have k0:0≤K:=le_trans zero_le_one kp
  have y0:0≤y:=le_trans zero_le_one yp
  have rp:0≤r:=(norm_nonneg _).trans p
  have Dp:0≤D:=by dsimp [D];positivity
  change N⁻¹≤β at bn
  have Nβ:1≤N*β:=by simpa only [mul_inv_cancel₀ Np.ne'] using mul_le_mul_of_nonneg_left bn Np.le
  have Ksq:K≤K^2:=by nlinarith only [mul_le_mul_of_nonneg_left kp k0]
  have P23:y^2≤y^4:=pow_le_pow_right₀ yp (by norm_num)
  have P46:y^4≤y^6:=pow_le_pow_right₀ yp (by norm_num)
  have S0:0≤K*sqrt β*y^3:=by positivity
  have Q:(K*sqrt β*y^3)^2=K^2*β*y^6:=by rw [mul_pow,mul_pow,sq_sqrt βp];ring
  have Sm:K^2*β*y^6≤1/16:=by nlinarith only [sm]
  have odd:K*sqrt β*y^3≤1:=by nlinarith only [Q,Sm]
  have rv:K*β*y^4≤K^2*β*y^6:=mul_le_mul (mul_le_mul_of_nonneg_right Ksq βp) P46 (by positivity) (by positivity)
  have ky:1≤K*y^2:=one_le_mul_of_one_le_of_one_le kp (one_le_pow₀ yp)
  have d:N*D≤3*K*y^2:=by
    change N*‖b‖≤_ at be;change N*‖k‖≤_ at ko;change N*r≤_ at re
    dsimp [D];rw [mul_add,mul_add]
    nlinarith only [be,ko,odd,re,rv,Sm,ky]
  have d2:N*D^2≤9*K^2*β*y^4:=by
    have sq:=pow_le_pow_left₀ (mul_nonneg Np.le Dp) d 2
    have s:=mul_le_mul_of_nonneg_left Nβ (by positivity : 0≤9*K^2*y^4)
    apply (mul_le_mul_iff_of_pos_left Np).mp
    nlinarith only [sq,s]
  have nα:N*(r+D^2)≤10*K^2*β*y^6:=by
    have Y:=mul_le_mul_of_nonneg_left P46 (by positivity : 0≤9*K^2*β)
    change N*r≤_ at re
    nlinarith only [re,rv,d2,Y]
  have Dsmall:D≤1/2:=by
    have v:=mul_le_mul_of_nonneg_right Nβ (by positivity : 0≤3*K*y^2)
    have ex:3*K*β*y^2≤3*K^2*β*y^6:=by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Ksq (by norm_num : (0:ℝ)≤3)) βp) (P23.trans P46) (by positivity) (by positivity)
    apply (mul_le_mul_iff_of_pos_left Np).mp
    have s:3*K^2*β*y^6≤1/2:=by nlinarith only [Sm]
    calc
      _ ≤3*K*y^2:=d
      _ ≤N*(3*K*β*y^2):=by nlinarith only [v]
      _ ≤N*(1/2):=mul_le_mul_of_nonneg_left (ex.trans s) Np.le
  have aSmall:N*(r+D^2)≤1:=by nlinarith only [nα,Sm]
  obtain ⟨nz,lg⟩:=log_from_row_jet (m:=mpv) (b:=b+k) (D:=D)
    (by simpa only [add_assoc] using p) (add_le_add_right (norm_add_le b k) _) Dsmall
  have kn:‖(n:ℂ)*k‖=(n:ℝ)*‖k‖:=by rw [norm_mul,Complex.norm_natCast]
  have e:=ProjectionDisk.adaptive_row_nfold n mpv (b+k) ((n:ℂ)*b) ((n:ℂ)*k) nz
    (by ring) lg aSmall (kn.trans_le (ko.trans odd))
  rw [kn] at e
  have ks:=pow_le_pow_left₀ (mul_nonneg Np.le (norm_nonneg _)) ko 2
  rw [Q] at ks
  apply e.trans;apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have an:=mul_le_mul_of_nonneg_left nα (by positivity :(0:ℝ)≤2*Real.exp 1)
  change 2*Real.exp 1*(N*(r+D^2))+(N*‖k‖)^2≤_
  nlinarith only [ks,an]

theorem true_signed_central_band {Ω:Type*}[MeasurableSpace Ω] (μ:Measure Ω)[IsProbabilityMeasure μ]
    (U V:Ω→ℂ)(t:Ω→ℝ)(um:Measurable U)(vm:Measurable V)(tm:Measurable t)(n:ℕ)(np:0<n)
    {J B H M β y:ℝ}(jp:0≤J)(bp:0≤B)(hp:0≤H)(mp:0≤M)(yp:1≤y)(bn:(n:ℝ)⁻¹≤β)
    (tp:∀ᵐx ∂μ,0≤t x)(tb:∀ᵐx ∂μ,t x≤B)
    (ub:∀ᵐx ∂μ,‖U x‖≤(J*y)*t x)(vb:∀ᵐx ∂μ,‖V x‖≤(J*y)*(t x)^2)
    (re:∀ᵐx ∂μ,(U x+V x).re≤H ∧ (-U x+V x).re≤H)
    (cu:(∫x,U x ∂μ)=0)(cv:(∫x,V x ∂μ)=0)
    (m₂:(n:ℝ)*(∫x,t x^2 ∂μ)≤M)(m₄:(n:ℝ)*(∫x,t x^4 ∂μ)≤β):
    let K:=centralConstant B H J M
    let G:=(n:ℂ)*(∫x,(U x)^2/2 ∂μ)
    let Q:=(n:ℂ)*(∫x,U x+U x*V x+U x^3/6 ∂μ)
    16*K^2*β*y^6≤1 →
    ‖(∫x,Complex.exp (U x+V x) ∂μ)^n-Complex.exp G*(1+Q)‖≤Real.exp G.re*((20*Real.exp 1+1)*K^2*β*y^6):=by
  intro K G Q₀ sm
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
  apply signed_moment_budget n np Kp yp bn P _ _ _ sm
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

theorem signed_rows_central {k Ω}[MeasurableSpace Ω](μ:Measure Ω)[IsProbabilityMeasure μ]
    (X D:Ω→V k)(xm:Measurable X)(dm:Measurable D)(n:ℕ)(hn:0<n)
    (r:Ω→ℝ)(rm:Measurable r){h B J M β:ℝ}(hp:0≤h)(bp:0≤B)(jp:1≤J)(mp:0≤M)
    (bb:(n:ℝ)⁻¹≤β)(bnd:∀x,0≤r x ∧ h*r x≤B)
    (xbound:∀x,‖X x‖≤r x)(dbound:∀x,‖D x‖≤J*(r x)^2)
    (ix:∀j,Integrable (fun x=>X x j) μ)(ixd:∀j,Integrable (fun x=>D x j) μ)
    (xc:∀j,∫x,X x j ∂μ=0)(dc:∀j,∫x,D x j ∂μ=0)
    (m₂:(n:ℝ)*(∫x,(h*r x)^2 ∂μ)≤M)(m₄:(n:ℝ)*(∫x,(h*r x)^4 ∂μ)≤β)
    (ξ:V k):
    let y:=1+sqrt (rowEnergy ξ)
    let G:=(n:ℂ)*(∫x,(src X h ξ x)^2/2 ∂μ)
    let H:=(k:ℝ)*(B+J*B^2)
    let K:=centralConstant B H ((k:ℝ)*J) M
    let Q:=(n:ℂ)*(∫x,src X h ξ x+src X h ξ x*src D (h^2) ξ x+(src X h ξ x)^3/6 ∂μ)
    16*K^2*β*y^6≤1→
    ‖(∫x,Complex.exp ((h:ℂ)*contourLoad (physicalRow X D 1 h) 1 ξ x) ∂μ)^n-
        Complex.exp G*(1+Q)‖≤Real.exp G.re*((20*Real.exp 1+1)*K^2*β*y^6):=by
  intro y G H K Q small
  have kp:0≤(k:ℝ):=Nat.cast_nonneg _
  have Jp:0≤J:=zero_le_one.trans jp
  have yp:1≤y:=by dsimp [y];linarith only [sqrt_nonneg (rowEnergy ξ)]
  have y0:0≤y:=zero_le_one.trans yp
  let t:=fun x=>h*r x
  let U:=src X h ξ
  let S:=src D (h^2) ξ
  have um:Measurable U:=measurable_const.mul (contourLoad_measurable X xm 1 ξ)
  have sm:Measurable S:=measurable_const.mul (contourLoad_measurable D dm 1 ξ)
  have u(x):‖U x‖≤(k*J*y)*t x:=by
    have v:=source_bound X h ξ x
    rw [abs_of_nonneg hp] at v
    have eq:=mul_le_mul_of_nonneg_left (xbound x) hp
    have f:=mul_le_mul_of_nonneg_left eq (mul_nonneg kp y0)
    change ‖U x‖≤(k:ℝ)*y*(h*‖X x‖) at v
    apply (v.trans f).trans
    dsimp only [t]
    have pos:0≤(k:ℝ)*y*(h*r x):=mul_nonneg (mul_nonneg kp y0) (mul_nonneg hp (bnd x).1)
    exact (le_mul_of_one_le_right pos jp).trans_eq (by ring)
  have sb (x):‖S x‖≤(k*J*y)*(t x)^2:=by
    have v:=source_bound D (h^2) ξ x
    rw [abs_of_nonneg (sq_nonneg _)] at v
    have f:=mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (dbound x) (sq_nonneg h)) (mul_nonneg kp y0)
    exact (v.trans f).trans_eq (by dsimp [t,y];ring)
  have rt(x):|(U x).re|≤(k:ℝ)*B:=by
    have w:=source_bound X h (0:V k) x
    rw [show rowEnergy (0:V k)=0 by simp [rowEnergy],sqrt_zero,add_zero,mul_one,abs_of_nonneg hp] at w
    have a:|(src X h ξ x).re|=|(src X h (0:V k) x).re|:=by rw [source_real,source_real]
    change |(src X h ξ x).re|≤_;rw [a]
    exact (Complex.abs_re_le_norm _).trans (w.trans (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (xbound x) hp).trans (bnd x).2) kp))
  have st(x):|(S x).re|≤(k:ℝ)*J*B^2:=by
    have w:=source_bound D (h^2) (0:V k) x
    rw [show rowEnergy (0:V k)=0 by simp [rowEnergy],sqrt_zero,add_zero,mul_one,abs_of_nonneg (sq_nonneg _)] at w
    have a:|(src D (h^2) ξ x).re|=|(src D (h^2) (0:V k) x).re|:=by rw [source_real,source_real]
    change |(src D (h^2) ξ x).re|≤_;rw [a]
    have f:=mul_le_mul_of_nonneg_left (dbound x) (sq_nonneg h)
    have g:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hp (bnd x).1) (bnd x).2 2) Jp
    exact (Complex.abs_re_le_norm _).trans (w.trans (by nlinarith only [mul_le_mul_of_nonneg_left f kp,mul_le_mul_of_nonneg_left g kp]))
  have rb(x):(U x+S x).re≤H ∧ (-U x+S x).re≤H:=by
    rw [add_re,add_re,neg_re];dsimp only [H];constructor <;> nlinarith only [(abs_le.mp (rt x)).1,(abs_le.mp (rt x)).2,(abs_le.mp (st x)).2]
  have g:=true_signed_central_band μ U S t um sm (measurable_const.mul rm) n hn (mul_nonneg kp Jp) bp (by dsimp [H];positivity) mp yp bb
    (ae_of_all _ fun x=>mul_nonneg hp (bnd x).1) (ae_of_all _ fun x=>(bnd x).2) (ae_of_all _ u) (ae_of_all _ sb) (ae_of_all _ rb)
    (source_center μ X ix xc h ξ) (source_center μ D ixd dc (h^2) ξ) m₂ m₄ small
  simpa only [U,S,source_scale,ofReal_one,one_mul,ofReal_neg,neg_one_mul] using g


#print axioms signed_rows_central
end SelfNormalized.EmpiricalCube
