import OrdinaryFitInterfaces
open MeasureTheory Set Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.OrdinaryCLT
open Experiments Specification EmpiricalOrdinary EmpiricalPrice EmpiricalGaussian

theorem fit_guard {p:ℕ}(P:RowLaw p){r s:ℝ}(rs:r≤s){m k:ℕ}{z:Rows m p×Rows k p}{h:ℝ}
    (safe:z∉badFit P h r):z∉badFit P h s:=by
  rintro (u|big)
  · exact safe (Or.inl u)
  · exact safe (Or.inr (rs.trans big))

/-- Positive constants in the true-data cutoff comparison precede the sample
size, parent and central level. The two remaining comparative inputs concern
ordinary *linear orthants*: one for the true parent, one for the fitted
empirical parent. No fitted-quantile independence or smoothness assumption is
made. -/
theorem fold_endpoint (p:ℕ){M κ K η U V:ℝ}(M0:0≤M)(kp:0<κ)(Kp:0<K)(ep:0<η)(el:η≤1/2)
    (U0:0≤U)(V0:0≤V)(out:outerLinear (p:=p+1) η M κ K U)(fit:conditionalLinear (p:=p+1) η M κ K V):
    ∃C:ℝ,0<C ∧ ∀{m k:ℕ}[NeZero (m+k)](P:RowLaw (p+1)),
      standardRows P→momentBound P 3 M→spectralBounds P κ K→0<m→0<k→
      let h:=(sqrt ((m+k:ℕ):ℝ))⁻¹
      (1/3≤(m:ℝ)*h^2)→(1/3≤(k:ℝ)*h^2)→∀a∈Icc η (1-η),
      |coverage P (empiricalSingle (n:=m+k) .upper) a-a|≤C*h:=by
  obtain ⟨s,F,B,sp,sb,Fp,Bp,face⟩:=uniform_fitted_face p kp Kp ep el
  obtain ⟨H,G,Hp,Gp,quant⟩:=actual_conditional_bracket p ep el (half_pos kp) (add_pos Kp (half_pos kp)) V0
  let d:ℝ:=((p+1:ℕ):ℝ)
  have dp:0<d:=by dsimp [d];positivity
  let B₀:=1+64*d
  have B0:0<B₀:=by dsimp [B₀];positivity
  let r:=min s (η/(4*G*B₀))
  have rp:0<r:=lt_min sp (by positivity)
  have rs:r≤s:=min_le_left ..
  have rcut:G*B₀*r≤η/4:=by
    have low:r≤η/(4*G*B₀):=min_le_right ..
    have a:=(le_div_iff₀ (by positivity:0<4*G*B₀)).mp low
    apply (le_div_iff₀ (by norm_num:0<(4:ℝ))).2
    convert a using 1 <;> ring
  let C₀:=F+2*H*B₀
  have C0:0<C₀:=by dsimp [C₀];positivity
  have Fs:F≤C₀:=by dsimp [C₀];linarith only [mul_nonneg Hp.le B0.le]
  let J:=1+d*M
  have J1:1≤J:=by dsimp [J];linarith only [mul_nonneg dp.le M0]
  let D:=4*d^2+4*d+1
  have D0:0≤D:=by dsimp [D];positivity
  let K₀:=d^2*F
  have K0:0≤K₀:=by dsimp [K₀];positivity
  let q:=1+4*K₀+4*K₀^2
  have q1:1≤q:=by dsimp [q];linarith only [K0,sq_nonneg K₀]
  let Z:=4*(4*(1+K₀)^3+1)*J
  have Z0:0≤Z:=by dsimp [Z];positivity
  let A:=2*sqrt (Real.pi/((1/3:ℝ)*(1/2)/4))
  have A0:0≤A:=by dsimp [A];positivity
  let C₁:=U+V+d*M+2*D*J/r+d*(16*A*C₀*(D*J)+2*A*(sqrt 2+32*Z))
  have C1:0≤C₁:=by dsimp [C₁];positivity
  let C:=1+4*q*J+C₁
  have Cp:0<C:=by dsimp [C];positivity
  refine ⟨C,Cp,?_⟩
  intro m k inst P std mom spec mp kp' h mh kh a aI
  let μ:=(P:Measure (Vec (p+1)));letI:IsProbabilityMeasure μ:=P.2
  let M₁:=Measure.pi (fun _:Fin m=>μ);let M₂:=Measure.pi (fun _:Fin k=>μ)
  letI:IsProbabilityMeasure M₁:=Measure.pi.instIsProbabilityMeasure _
  letI:IsProbabilityMeasure M₂:=Measure.pi.instIsProbabilityMeasure _
  let n:=m+k;let PP:=Measure.pi (fun _:Fin (m+k)=>μ)
  letI:IsProbabilityMeasure PP:=Measure.pi.instIsProbabilityMeasure _
  have np:0<((m+k:ℕ):ℝ):=by exact_mod_cast NeZero.pos (m+k)
  have h0:0<h:=inv_pos.mpr (sqrt_pos.mpr np)
  have hs:((m+k:ℕ):ℝ)*h^2=1:=by dsimp only [h];rw [inv_pow,sq_sqrt np.le,mul_inv_cancel₀ np.ne']
  have h1:h≤1:=inv_le_one_of_one_le₀ (by simpa using sqrt_le_sqrt (by exact_mod_cast NeZero.one_le (n:=m+k):(1:ℝ)≤((m+k:ℕ):ℝ)))
  by_cases small:4*q*(h*J)≤1
  · let L:=fitL (correl P) a;let t:=upperScatterRadius (correl P,a)
    let data:=glue (X:=Vec (p+1)) m k
    let Y:=faceRow P L h
    let qx:=fun z:Rows m (p+1)×Rows k (p+1)=>critical (sampleFactor (data z)) false a
    let dx:=fun z:Rows m (p+1)×Rows k (p+1)=>H*(h*conditionalBudget (data z))
    let w(s:ℕ)(x:Rows s (p+1)):=2*C₀*foldWidth P h x
    let S(s:ℕ)(j:Fin (p+1))(x:Rows s (p+1)):=h*∑i,Y (x i) j
    obtain ⟨Zbad,Zmass,Zgood⟩:=fit (m+k) P std mom spec
    let BAD:=badFit (m:=m) (k:=k) P h r ∪ data ⁻¹' Zbad
    have ga(z)(ok:z∉BAD):z∉badFit P h r:=fun b=>ok (Or.inl b)
    have gz(z)(ok:z∉BAD):data z∉Zbad:=fun b=>ok (Or.inr b)
    have Rfit:=face P std mom spec h0 hs a aI
    have coeff(j i l):|L j i l|≤F:=Rfit.1 j i l
    have span(z)(ok:z∉BAD):=Rfit.2 z (fit_guard P rs (ga z ok))
    have raw(z)(ok:z∉BAD):=regular_fit (M:=M) P std h0 hs rp (rs.trans sb) z (ga z ok)
    have scale(z)(ok:z∉BAD):=regular_scale P std h0 hs rp (rs.trans sb) z (ga z ok)
    have brackets(z)(ok:z∉BAD):empirical (data z) {y|maximum .upper y≤qx z-dx z}<a ∧
       a≤empirical (data z) {y|maximum .upper y≤qx z+dx z}:=by
      have smallR:= (raw z ok).2.1
      have scalar:= (scale z ok).2.2
      have smallCut:G*(h*conditionalBudget (data z))≤η/4:=by
        apply (mul_le_mul_of_nonneg_left scalar Gp.le).trans
        apply le_trans _ rcut
        change G*(B₀*(foldWidth P h z.1+foldWidth P h z.2))≤G*B₀*r
        rw [←mul_assoc];exact mul_le_mul_of_nonneg_left smallR.le (mul_nonneg Gp.le B0.le)
      have zs:=Zgood (data z) (gz z ok) (scale z ok).1 (scale z ok).2.1
        (fun j=>((raw z ok).2.2.2.2.2.1 j).1) (span z ok).1
      exact quant (data z) (fun j=>((raw z ok).2.2.2.2.2.1 j).1) (span z ok).1 zs smallCut a aI
    have den(z)(ok:z∉BAD)(j):0<columnNorm (data z) j:=((raw z ok).2.2.2.2.2.1 j).2.2.2.1
    have lin(z)(ok:z∉BAD)(j):
       |(h*∑i,data z i j - h*columnNorm (data z) j*qx z) -(S m j z.1+S k j z.2-t)|+
       h*columnNorm (data z) j*dx z ≤ w m z.1+w k z.2:=by
      apply fitted_face_linear P L h0 C0.le (fun _=>t) z j (raw z ok).1
      · apply ((span z ok).2.2.2.2 j).trans
        exact mul_le_mul_of_nonneg_right Fs (add_nonneg (Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>sq_nonneg _))) (Finset.sum_nonneg (fun _ _=>sq_nonneg _)))
      · have col:h*columnNorm (data z) j≤2:=by
          rw [rawSecond_norm _ h0]
          have lo:0≤rawSecond h (data z) j j:=(by norm_num:0≤(1/2:ℝ)).trans ((raw z ok).2.2.2.2.2.1 j).2.1
          have b:=((raw z ok).2.2.2.2.2.1 j).2.2.1
          have u:=sqrt_le_sqrt (show rawSecond h (data z) j j≤(2:ℝ)^2 by linarith only [b,show (2:ℝ)≤2^2 by norm_num])
          rwa [sqrt_sq (by norm_num)] at u
        let S₃:=foldThird h z.1+foldThird h z.2
        have sc:h*conditionalBudget (data z)≤B₀*(h*(1+S₃)):=by
          have e:= (sample_mark_id P hs z (raw z ok).1 0 0).2.2
          have inv:((m+k:ℕ):ℝ)⁻¹=h^2:=by rw [inv_eq_one_div,div_eq_iff np.ne',mul_comm];exact hs.symm
          have X:(h^2*∑i,‖data z i‖^3)=S₃:=e
          dsimp only [conditionalBudget];rw [inv]
          change h*(1+(d*64)*(h^2*∑i,‖data z i‖^3))≤_
          rw [X];have sp3:0≤S₃:=by dsimp [S₃,foldThird];positivity
          dsimp only [B₀];nlinarith only [mul_nonneg h0.le dp.le,mul_nonneg h0.le sp3]
        have dpos:0≤dx z:=by dsimp [dx,conditionalBudget];positivity
        have sp3:0≤S₃:=by dsimp [S₃,foldThird];positivity
        dsimp only [dx]
        apply (mul_le_mul_of_nonneg_right col dpos).trans
        change 2*(H*(h*conditionalBudget (data z)))≤C₀*h*(1+foldThird h z.1+foldThird h z.2)
        have const:2*H*B₀≤C₀:=by dsimp only [C₀];linarith only [Fp]
        dsimp only [S₃] at sc sp3
        nlinarith only [mul_le_mul_of_nonneg_left sc (by positivity:0≤2*H),
          mul_le_mul_of_nonneg_right const (mul_nonneg h0.le (show 0≤1+(foldThird h z.1+foldThird h z.2) by linarith only [sp3]))]
    let b:=fun j:Fin (p+1)=>∫x,Y x j ∂μ
    let v:=fun j:Fin (p+1)=>∫x,(Y x j-b j)^2 ∂μ
    have moments:=faceRow_regular P std mom h0 h1 Fp.le L coeff small
    obtain ⟨wm,wp,wi,we⟩:=foldWidth_budget P std mom h0 mp (Nat.le_add_right m k) hs
    obtain ⟨vm,vp,vi,ve⟩:=foldWidth_budget P std mom h0 kp' (Nat.le_add_left k m) hs
    have wm'(s:ℕ)(me:Measurable (foldWidth (m:=s) P h)):Measurable (w s):=measurable_const.mul me
    have charge:=fitted_iid_coverage P (fun j x=>Y x j) b v (fun _=>t) h (1/2) 2 Z (1/3) a h0
      (by norm_num) (by norm_num) (ep.trans_le aI.1) (by linarith only [aI.2,ep]) mh kh
      (fun j=>(measurable_pi_apply _).comp (faceRow_meas _ _ _)) moments (w m) (w k) qx dx BAD
      (wm' m wm) (wm' k vm) (wi.const_mul _) (vi.const_mul _)
      (fun z=>mul_nonneg (by positivity) (wp z)) (fun z=>mul_nonneg (by positivity) (vp z)) brackets den lin
    have outer:|(M₁.prod M₂).real {z:Rows m (p+1)×Rows k (p+1)|∀j,S m j z.1+S k j z.2≤t}-a|≤U*h:=by
      have orig:=out (m+k) P std mom spec a aI
      change |PP.real {z|∀j,h*(∑i,Y (z i) j)≤t}-a|≤U*h at orig
      have MP:Measure.map data (M₁.prod M₂)=PP:=(glue_preserves μ m k).map_eq
      have ev: PP.real {z|∀j,h*(∑i,Y (z i) j)≤t}=(M₁.prod M₂).real {z:Rows m (p+1)×Rows k (p+1)|∀j,S m j z.1+S k j z.2≤t}:=by
        rw [←MP];simp only [Measure.real,data.measurableEmbedding.map_apply];congr 2;ext z
        change (∀j,h*(∑i,Y (glue _ _ z i) j)≤t)↔∀j,S m j z.1+S k j z.2≤t
        apply forall_congr';intro j;rw [sum_glue z (fun y=>Y y j),mul_add]
      rwa [ev] at orig
    have zbad:(M₁.prod M₂).real (data ⁻¹' Zbad)≤V*h:=by
      have eq:(M₁.prod M₂).real (data ⁻¹' Zbad)=PP.real Zbad:=by
        have MP:Measure.map data (M₁.prod M₂)=PP:=(glue_preserves μ m k).map_eq
        rw [←MP];simp only [Measure.real,data.measurableEmbedding.map_apply]
      exact eq.trans_le Zmass
    have badBound:(M₁.prod M₂).real BAD≤(h*(d*M)+2*foldBudget (p+1) M h/r)+V*h:=
      (measureReal_union_le ..).trans (add_le_add (badFit_cost P std mom h0 rp mp kp' hs) zbad)
    have regular:h*J≤1:=by nlinarith only [small,mul_le_mul_of_nonneg_right q1 (mul_nonneg h0.le (zero_le_one.trans J1))]
    have cost:=foldBudget_linear (p+1) h0.le h1 (mul_nonneg dp.le M0) regular
    change foldBudget (p+1) M h≤D*(h*J) at cost
    change (∫x,foldWidth P h x ∂M₁)≤foldBudget (p+1) M h at we
    change (∫x,foldWidth P h x ∂M₂)≤foldBudget (p+1) M h at ve
    have tot:(∫x,w m x ∂M₁)+(∫x,w k x ∂M₂)≤4*C₀*(D*(h*J)):=by
      dsimp only [w];rw [integral_const_mul,integral_const_mul]
      nlinarith only [mul_le_mul_of_nonneg_left (we.trans cost) C0.le,mul_le_mul_of_nonneg_left (ve.trans cost) C0.le]
    have br:2*foldBudget (p+1) M h/r≤2*(D*(h*J))/r:=by gcongr
    apply charge.trans
    change |(M₁.prod M₂).real {z|∀j,S m j z.1+S k j z.2≤t}-a|+(M₁.prod M₂).real BAD+
      d*(4*A*((∫x,w m x ∂M₁)+(∫x,w k x ∂M₂))+2*A*h*(sqrt 2+16*Z/(1/2)))≤C*h
    rw [show 16*Z/(1/2)=32*Z by ring]
    apply (add_le_add (add_le_add outer badBound) (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left tot (by positivity:0≤4*A)) _) dp.le)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right (show C₁≤C by dsimp [C];linarith only [mul_nonneg (zero_le_one.trans q1) (zero_le_one.trans J1)]) h0.le)
    dsimp only [C₁]
    calc _ ≤ U*h+(h*(d*M)+2*(D*(h*J))/r+V*h)+d*(4*A*(4*C₀*(D*(h*J)))+2*A*h*(sqrt 2+32*Z)):=by gcongr
         _ = _:=by ring
  · have bounded:0≤coverage P (empiricalSingle (n:=m+k) .upper) a ∧ coverage P (empiricalSingle (n:=m+k) .upper) a≤1:=
      ⟨measureReal_nonneg (μ:=PP) (s:=_),measureReal_le_one (μ:=PP) (s:=_)⟩
    have ub:|coverage P (empiricalSingle (n:=m+k) .upper) a-a|≤1:=abs_le.mpr ⟨by linarith only [bounded.1,aI.2,ep],by linarith only [bounded.2,aI.1,ep]⟩
    apply ub.trans
    dsimp only [C];nlinarith only [(lt_of_not_ge small).le,mul_nonneg C1 h0.le,h0.le]
end SelfNormalized.OrdinaryCLT
