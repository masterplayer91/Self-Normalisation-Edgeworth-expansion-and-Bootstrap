import Wild42Support
noncomputable section
set_option maxHeartbeats 3100000

-- Scalar Gaussian exponent proof from OrdinaryWildThreeHalves, lines 7511–7710.
/-! ## One-row quadratic tilting under a polynomial moment -/

section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- One-row exponential used to localize a self-normalized exceedance. -/
def quadraticWeight (u:ℝ):ℝ:=exp (u-u^2/2)
def canonicalConstant:ℝ:= 8*(4+exp 1)*exp 2+exp 1+4

theorem quadraticWeight_cap (u:ℝ):quadraticWeight u≤exp 1:=exp_le_exp.mpr (by nlinarith only [sq_nonneg (u-1)])

private theorem canonicalConstant_pos:0<canonicalConstant:=by unfold canonicalConstant;positivity

/-- The quadratic term cancels in the one-row expansion. The global bound
requires no exponential moment, including for the squared observations. -/
theorem quadraticWeight_cubic (u:ℝ):quadraticWeight u≤1+u+canonicalConstant*|u|^3:=by
  by_cases h:|u|≤1
  · let z:=u-u^2/2
    have absz:|z|≤2*|u|:=by
      have b:=abs_sub u (u^2/2)
      have sq:u^2≤|u|:=by nlinarith only [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr h),sq_abs u]
      dsimp only [z]; rw [abs_of_nonneg (by positivity : 0≤u^2/2)] at b;linarith only [b,sq,abs_nonneg u]
    have abs2:|z|≤2:=by linarith only [absz,h]
    have tay:=complex_quadratic_remainder (z:ℂ)
    have common:(Complex.exp (z:ℂ)-(1+(z:ℂ)+(z:ℂ)^2/2))=((exp z-(1+z+z^2/2):ℝ):ℂ):=by push_cast;rfl
    rw [common,Complex.norm_real,Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs] at tay
    have f:= (le_abs_self _).trans tay
    have b3:|z|^3≤8*|u|^3:=by convert pow_le_pow_left₀ (abs_nonneg z) absz 3 using 1;ring
    have bnd:(4+exp 1)*exp |z| * |z|^3≤ (4+exp 1)*exp 2*(8*|u|^3):=by
      exact mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr abs2) (by positivity)) b3 (by positivity) (by positivity)
    have cube: -(u^3)≤|u|^3:=by rw [←abs_pow];exact neg_le_abs _
    have fourth:u^4≤|u|^3:=by
      have z':=mul_le_mul_of_nonneg_left h (show 0≤|u|^3 by positivity)
      rw [←pow_succ,mul_one,←abs_pow,abs_of_nonneg (by positivity:0≤u^4)] at z';exact z'
    have pol:1+z+z^2/2≤1+u+|u|^3:=by dsimp only [z];nlinarith only [cube,fourth,show 0≤|u|^3 by positivity]
    change exp z≤_
    dsimp only [canonicalConstant]
    nlinarith only [f,bnd,pol,mul_nonneg (exp_pos 1).le (show 0≤|u|^3 by positivity),show 0≤|u|^3 by positivity]
  · have hh:1≤|u|:=(lt_of_not_ge h).le
    have cu:|u|≤|u|^3:=by simpa only [pow_one] using pow_le_pow_right₀ hh (by decide:1≤3)
    have e:exp 1≤exp 1*|u|^3:=le_mul_of_one_le_right (exp_pos _).le (hh.trans cu)
    have pos:0≤8*(4+exp 1)*exp 2*|u|^3:=by positivity
    dsimp only [canonicalConstant]
    nlinarith only [quadraticWeight_cap u,neg_le_abs u,cu,e,pos,abs_nonneg u]

theorem quadraticWeight_mean {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (X:α→ℝ) (xm:Measurable X) {M:ℝ} (im:Integrable (fun x=>X x^4) (P:Measure α))
    (zero:(∫x,X x ∂(P:Measure α))=0) (four:(∫x,X x^4 ∂(P:Measure α))≤M) (l:ℝ):
    (∫x,quadraticWeight (l*X x) ∂(P:Measure α))≤exp (canonicalConstant*(1+M)*|l|^3):=by
  let μ:Measure α:=P
  have mom (x:α) : |X x|≤1+X x^4 ∧ |X x|^3≤1+X x^4 := by
    have p:0≤X x^4:=by positivity
    by_cases h:|X x|≤1
    · have a:=pow_le_pow_left₀ (abs_nonneg _) h 3;rw [one_pow] at a;exact ⟨by linarith only [h,p],by linarith only [a,p]⟩
    · have h':1≤|X x|:=le_of_lt (lt_of_not_ge h)
      have p':|X x|^4=X x^4:=by rw [←abs_pow,abs_of_nonneg p]
      have a:=pow_le_pow_right₀ h' (by decide:1≤4)
      have b:=pow_le_pow_right₀ h' (by decide:3≤4)
      rw [pow_one,p'] at a;rw [p'] at b;exact ⟨by linarith only [a],by linarith only [b]⟩
  have control:Integrable (fun x=>1+X x^4) μ:=(integrable_const (1:ℝ)).add im
  have xi:Integrable X μ:=control.mono' xm.aestronglyMeasurable (ae_of_all _ (fun x=>(mom x).1))
  have c3:Integrable (fun x=>|X x|^3) μ:=control.mono' (xm.abs.pow_const 3).aestronglyMeasurable (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity:0≤|X x|^3)];exact (mom x).2))
  have qb:Integrable (fun x=>quadraticWeight (l*X x)) μ:=int_bdd μ (by unfold quadraticWeight;fun_prop) (V:=exp 1) (fun x=>by
    rw [abs_of_pos (show 0<quadraticWeight (l*X x) from exp_pos _)];exact quadraticWeight_cap _)
  let C:=canonicalConstant*|l|^3
  have cn:0≤C:=mul_nonneg canonicalConstant_pos.le (by positivity)
  have third:(∫x,|X x|^3 ∂μ)≤1+M:=by
    have m:=integral_mono c3 control (fun x=>(mom x).2)
    rw [integral_add (integrable_const _) im] at m;simp only [integral_const,measureReal_univ_eq_one,one_smul] at m
    exact m.trans (add_le_add_left four 1)
  have ii:Integrable (fun x=>1+l*X x) μ:=(integrable_const (1:ℝ)).add (xi.const_mul l)
  have sub: (∫x,quadraticWeight (l*X x) ∂μ)≤∫x,1+l*X x+C*|X x|^3 ∂μ:=by
    apply integral_mono qb (((integrable_const (1:ℝ)).add (xi.const_mul l)).add (c3.const_mul C))
    intro x;change quadraticWeight (l*X x)≤1+l*X x+C*|X x|^3;convert quadraticWeight_cubic (l*X x) using 1; dsimp only [C];rw [abs_mul,mul_pow];ring
  rw [integral_add ii (c3.const_mul C),integral_add (integrable_const _) (xi.const_mul _),integral_const,measureReal_univ_eq_one,one_smul,integral_const_mul,integral_const_mul] at sub
  change (∫x,X x ∂μ)=0 at zero;rw [zero,mul_zero,add_zero] at sub
  apply sub.trans
  have b:=mul_le_mul_of_nonneg_left third cn
  exact (add_le_add_left b 1).trans ((by dsimp only [C];rw [show canonicalConstant*|l|^3*(1+M)=canonicalConstant*(1+M)*|l|^3 by ring];simpa only [add_comm (1:ℝ)] using Real.add_one_le_exp (canonicalConstant*(1+M)*|l|^3)))

end OrdinaryWildThreeHalves
end

/-! ## The observed denominator under quadratic tilting -/

section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- Average the quadratic tilt after multiplying by the observed denominator.
The integrand may be unbounded in the data; a single square moment per row is
sufficient for this step. -/
theorem canonical_denominator_moment {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (n:ℕ) [NeZero n] (X:α→ℝ) (xm:Measurable X) {M:ℝ} (im:Integrable (fun x=>X x^4) (P:Measure α))
    (xi:Integrable (fun x=>X x^2) (P:Measure α)) (zero:(∫x,X x ∂(P:Measure α))=0)
    (var:(∫x,X x^2 ∂(P:Measure α))=1) (four:(∫x,X x^4 ∂(P:Measure α))≤M) (l:ℝ) :
    let Q:=fun x:Fin n→α=>∑i,X (x i)^2
    let W:=fun x:Fin n→α=>∏i,quadraticWeight (l*X (x i))
    Integrable (fun x=>sqrt (Q x)*W x) (sample P n) ∧
    (∫x,sqrt (Q x)*W x ∂sample P n)≤
       (1+exp 1)*sqrt n*exp ((n:ℝ)*canonicalConstant*(1+M)*|l|^3) := by
  classical
  intro Q W
  let μ:Measure α:=P
  let S:=sample P n
  let f:=fun x=>quadraticWeight (l*X x)
  let m:=∫x,f x ∂μ
  let V:=canonicalConstant*(1+M)*|l|^3
  have mn:0≤m:=integral_nonneg fun x=>(exp_pos _).le
  have M0:0≤M:=(integral_nonneg (μ:=μ) (fun x=>show 0≤X x^4 by positivity)).trans four
  have C0:0≤canonicalConstant:=by dsimp [canonicalConstant];positivity
  have vn:0≤V:=by dsimp only [V];positivity
  have mcap:m≤exp V:=quadraticWeight_mean P X xm im zero four l
  have fm:Measurable f:=by dsimp [f,quadraticWeight];fun_prop
  have fp(y):0≤f y:=(exp_pos _).le
  have fb(y):f y≤exp 1:=quadraticWeight_cap _
  have wm:Measurable W:=Finset.measurable_prod _ fun i _=>fm.comp (measurable_pi_apply i)
  have wp(x):0≤W x:=prod_nonneg fun i _=>fp (x i)
  have wb(x):W x≤(exp 1)^n:=by simpa only [prod_const,card_univ,Fintype.card_fin] using prod_le_prod (s:=(univ:Finset (Fin n))) (fun i _=>fp (x i)) (fun i _=>fb (x i))
  have wi:Integrable W S:=int_bdd _ wm (fun x=>by rw [abs_of_nonneg (wp x)];exact wb x)
  have np:0<(n:ℝ):=Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  have sp:=sqrt_pos.mpr np
  let ms:∀_:Fin n,MeasureSpace α:=fun _=>⟨μ⟩
  have fact(F:Fin n→α→ℝ): (∫x,∏i,F i (x i) ∂S)=∏i,∫y,F i y ∂μ:=
    @integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>α) F ms (fun _=>inferInstanceAs (SigmaFinite μ))
  have mg:(∫x,W x ∂S)≤exp ((n:ℝ)*V):=by
    change (∫x,∏i,f (x i) ∂S)≤_;rw [fact (fun _=>f),prod_const,card_univ,Fintype.card_fin,Real.exp_nat_mul]
    exact pow_le_pow_left₀ mn mcap _
  have qxm(i:Fin n):Measurable (fun x:Fin n→α=>X (x i)^2):=(xm.comp (measurable_pi_apply i)).pow_const 2
  have qxi(i:Fin n):Integrable (fun x:Fin n→α=>X (x i)^2) S:=by
    have mp: MeasurePreserving (fun x:Fin n→α=>x i) S μ:=by
      refine ⟨measurable_pi_apply i,?_⟩
      ext s hs
      rw [Measure.map_apply (measurable_pi_apply i) hs]
      change (Measure.pi fun _:Fin n=>μ) (Function.eval i ⁻¹' s)=μ s
      rw [←Set.univ_pi_update_univ,Measure.pi_pi]
      rw [←Finset.prod_erase_mul _ _ (mem_univ i)]
      simp only [Function.update_self]
      have e:(∏j∈(univ:Finset (Fin n)).erase i, μ ((Function.update (fun _:Fin n=>(Set.univ:Set α)) i s) j))=1:=by
        apply prod_eq_one
        intro j hj
        rw [Function.update_of_ne (mem_erase.mp hj).1,measure_univ]
      rw [e,one_mul]
    exact (mp.integrable_comp xi.aestronglyMeasurable).mpr xi
  have rowI(i:Fin n):Integrable (fun x:Fin n→α=>X (x i)^2*W x) S:=by
    apply ((qxi i).mul_const ((exp 1)^n)).mono' ((qxm i).mul wm).aestronglyMeasurable
    filter_upwards with x;rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (wp x))]
    exact mul_le_mul_of_nonneg_left (wb x) (sq_nonneg _)
  have qs:Integrable (fun x=>Q x*W x) S:=by
    have id(x):Q x*W x=∑i,X (x i)^2*W x:=by dsimp only [Q];rw [sum_mul]
    simp_rw [id];exact integrable_finset_sum _ fun i _=>rowI i
  have diag:(∫y,X y^2*f y ∂μ)≤exp 1:=by
    have cap(y):X y^2*f y≤X y^2*exp 1:=mul_le_mul_of_nonneg_left (fb y) (sq_nonneg _)
    have ii:Integrable (fun y=>X y^2*f y) μ:=(xi.mul_const _).mono' (((xm.pow_const 2).mul fm).aestronglyMeasurable)
      (ae_of_all μ fun y=>by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sq_nonneg _) (fp y))];exact cap y)
    have b:=integral_mono ii (xi.mul_const _) cap;rw [integral_mul_const,var,one_mul] at b;exact b
  have mark(i:Fin n):(∫x,X (x i)^2*W x ∂S)≤exp 1*exp ((n:ℝ)*V):=by
    let g:=fun j y=>if j=i then X y^2*f y else f y
    have pt(x):X (x i)^2*W x=∏j,g j (x j):=by
      change X (x i)^2*(∏j,f (x j))=_
      rw [←prod_erase_mul _ _ (mem_univ i),←prod_erase_mul _ _ (mem_univ i)]
      have er:(∏j∈univ.erase i,g j (x j))=∏j∈univ.erase i,f (x j):=prod_congr rfl fun j hj=>if_neg (mem_erase.mp hj).1
      rw [er];simp [g];ring
    simp_rw [pt];rw [fact g,←prod_erase_mul _ _ (mem_univ i)]
    have er:(∏j∈univ.erase i,∫y,g j y ∂μ)=m^(n-1):=by
      have ev(j)(hj:j∈univ.erase i):(∫y,g j y ∂μ)=m:=by simp [g,(mem_erase.mp hj).1,m]
      rw [prod_congr rfl ev,prod_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin]
    rw [er];simp only [g,if_pos rfl]
    have nb:((n-1:ℕ):ℝ)≤n:=by exact_mod_cast Nat.sub_le n 1
    have hpow:m^(n-1)≤exp ((n:ℝ)*V):=by
      apply (pow_le_pow_left₀ mn mcap _).trans;rw [←Real.exp_nat_mul];apply exp_le_exp.mpr;exact mul_le_mul_of_nonneg_right nb vn
    exact (mul_le_mul hpow diag (integral_nonneg (fun y=>mul_nonneg (sq_nonneg _) (fp y))) (exp_pos _).le).trans_eq (mul_comm ..)
  have m2:(∫x,Q x*W x ∂S)≤(n:ℝ)*(exp 1*exp ((n:ℝ)*V)):=by
    dsimp only [Q];simp_rw [sum_mul];rw [integral_finset_sum _ (fun i _=>rowI i)]
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using sum_le_sum (s:=univ) (fun i _=>mark i)
  have qm:Measurable Q:=Finset.measurable_sum _ fun i _=>qxm i
  have qn(x):0≤Q x:=sum_nonneg fun i _=>sq_nonneg _
  have major(x):sqrt (Q x)*W x≤sqrt n*W x+(Q x*W x)/sqrt n:=by
    have b:sqrt (Q x)≤sqrt n+Q x/sqrt n:=by
      apply le_of_mul_le_mul_right _ sp
      rw [add_mul,div_mul_cancel₀ _ sp.ne']
      nlinarith only [sq_nonneg (sqrt (Q x)-sqrt n),sq_sqrt (qn x),sq_sqrt np.le,qn x,np.le]
    convert mul_le_mul_of_nonneg_right b (wp x) using 1;ring
  have mi:Integrable (fun x=>sqrt n*W x+(Q x*W x)/sqrt n) S:=(wi.const_mul _).add (qs.div_const _)
  have ii:Integrable (fun x=>sqrt (Q x)*W x) S:=mi.mono' (qm.sqrt.mul wm).aestronglyMeasurable (ae_of_all S fun x=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (wp x))];exact major x)
  refine ⟨ii,(integral_mono ii mi major).trans ?_⟩
  rw [integral_add (wi.const_mul _) (qs.div_const _),integral_const_mul,integral_div]
  apply (add_le_add (mul_le_mul_of_nonneg_left mg sp.le) (div_le_div_of_nonneg_right m2 sp.le)).trans_eq
  have frac: (n:ℝ)*(exp 1*exp ((n:ℝ)*V))/sqrt n = sqrt n*(exp 1*exp ((n:ℝ)*V)):=by
    apply (div_eq_iff sp.ne').mpr
    calc _ = ((sqrt n)^2)*(exp 1*exp ((n:ℝ)*V)) := by rw [sq_sqrt np.le]
         _ = _ := by ring
  rw [frac];dsimp only [V];ring

end OrdinaryWildThreeHalves
end
end
