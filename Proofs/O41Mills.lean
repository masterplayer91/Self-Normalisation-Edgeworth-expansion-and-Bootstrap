import O41Basic
noncomputable section

-- OrdinaryWildThreeHalves.lean, lines 5987 to 6099
section
open MeasureTheory Set Finset Real ProbabilityTheory
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

private theorem cos_at_most_one_lower (v : ℝ) (hv : |v| ≤ 1) : (1 / 2 : ℝ) ≤ cos v := by
  have h : |v|^2 ≤ (1:ℝ)^2 := pow_le_pow_left₀ (abs_nonneg v) hv 2
  rw [sq_abs,one_pow] at h
  linarith only [h, Real.one_sub_sq_div_two_le_cos (x:=v)]

set_option maxHeartbeats 700000 in
/-- A finite Fourier band suffices for scalar anti-concentration, uniformly
in the center, with no smoothing logarithm or nonlattice assumption. -/
theorem small_ball_from_cosine_band {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsProbabilityMeasure μ] (X:Ω→ℝ) (xm:Measurable X) {T c:ℝ} (tp:0<T) (cp:0<c)
    (band:∀z t:ℝ,|t|≤T → (∫x,cos (t*(X x-z)) ∂μ)≤exp (-c*t^2))
    (z h:ℝ) (hn:0≤h) :
    μ.real {x | |X x-z|≤h} ≤ 4*sqrt (π/c)*(h+2/T) := by
  let u:ℝ:=(h+2/T)⁻¹
  have hp:0<h+2/T:=by positivity
  have up:0<u:=inv_pos.mpr hp
  have ut:2*u≤T:=by change 2*(h+2/T)⁻¹≤T;rw [←div_eq_mul_inv,div_le_iff₀ hp];field_simp; nlinarith
  have uh:u*h≤1:=by
    change (h+2/T)⁻¹*h≤1;rw [inv_mul_eq_div,div_le_one hp];linarith [show 0≤2/T by positivity]
  let ρ:Measure ℝ:=volume.restrict (Set.Icc 0 u)
  haveI:IsFiniteMeasure ρ:=inferInstanceAs (IsFiniteMeasure (volume.restrict (Set.Icc (0:ℝ) u)))
  have mass:ρ.real univ=u:=by
    simp [ρ,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal up.le]
  let F:=fun (x:Ω) (y:ℝ)=>cos (y*(X x-z))
  let H:=fun x=>∫y,F x y ∂ρ
  have fm:Measurable (Function.uncurry F):=Real.continuous_cos.measurable.comp (measurable_snd.mul ((xm.comp measurable_fst).sub_const _))
  have hm:Measurable H:=fm.stronglyMeasurable.integral_prod_right'.measurable
  have fbound(x:Ω)(y:ℝ):|F x y|≤1:=abs_cos_le_one _
  have fslice(x:Ω):Measurable (F x):=Real.continuous_cos.measurable.comp (measurable_id.mul_const (X x-z))
  have hb(x):|H x|≤u:=by
    have b:=norm_integral_le_of_norm_le_const (μ:=ρ) (f:=F x) (C:=1) (ae_of_all ρ (fbound x))
    simpa only [Real.norm_eq_abs,one_mul,mul_one,mass] using b
  let E: Set Ω:={x | |X x-z|≤h}
  have em:MeasurableSet E:=measurableSet_le ((xm.sub_const _).abs) measurable_const
  have low(x)(hx:x∈E):u/2≤H x:=by
    have pt:∀ᵐ y ∂ρ,(1/2:ℝ)≤F x y:=by
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=u))] with y hy
      have a:|y*(X x-z)|≤1:=by
        rw [abs_mul,abs_of_nonneg hy.1];exact (mul_le_mul hy.2 hx (abs_nonneg _) up.le).trans uh
      exact cos_at_most_one_lower _ a
    have i:Integrable (F x) ρ:=int_bdd _ (fslice x) (fbound x)
    have b:=integral_mono_ae (μ:=ρ) (integrable_const (1/2:ℝ)) i pt
    simp only [integral_const,smul_eq_mul,mass] at b
    change u/2≤∫y,F x y ∂ρ; linarith only [b]
  have hi:Integrable (fun x=>H x^2) μ:=int_bdd _ (hm.pow_const 2) (V:=u^2) fun x=>by
    rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (hb _) 2
  have lower:(u/2)^2*μ.real E≤∫x,H x^2 ∂μ:=by
    have li:=integral_mono_ae (μ:=μ.restrict E) (integrable_const ((u/2)^2)) hi.integrableOn
      ((ae_restrict_mem em).mono fun x hx=>pow_le_pow_left₀ (by positivity:u/2≥0) (low x hx) 2)
    have a:=li.trans (setIntegral_le_integral hi (ae_of_all μ fun x=>sq_nonneg (H x)))
    simpa [integral_const,Measure.real,em,mul_comm] using a
  let J:=fun (x:Ω) (w:ℝ×ℝ)=>F x w.1*F x w.2
  have jm:Measurable (Function.uncurry J):=by
    let Y:=fun q:Ω×(ℝ×ℝ)=>X q.1-z
    have my:Measurable Y:=(xm.comp measurable_fst).sub_const z
    have m₁:Measurable (fun q:Ω×(ℝ×ℝ)=>q.2.1):=measurable_fst.comp measurable_snd
    have m₂:Measurable (fun q:Ω×(ℝ×ℝ)=>q.2.2):=measurable_snd.comp measurable_snd
    exact (Real.continuous_cos.measurable.comp (m₁.mul my)).mul (Real.continuous_cos.measurable.comp (m₂.mul my))
  have jb(x:Ω)(w:ℝ×ℝ):|J x w|≤1:=by
    dsimp only [J];rw [abs_mul];simpa only [mul_one] using mul_le_mul (fbound x w.1) (fbound x w.2) (abs_nonneg _) (by norm_num:0≤(1:ℝ))
  have ji:Integrable (Function.uncurry J) (μ.prod (ρ.prod ρ)):=int_bdd _ jm (V:=1) (fun v=>jb v.1 v.2)
  have rep:(∫x,H x^2 ∂μ)=∫w,∫x,J x w ∂μ ∂(ρ.prod ρ):=by
    rw [←integral_integral_swap ji];apply integral_congr_ae;filter_upwards with x
    exact (by simpa [H,J,sq] using (integral_prod_mul (μ:=ρ) (ν:=ρ) (F x) (F x)).symm)
  let K:=fun w:ℝ×ℝ=>exp (-c*(w.2-w.1)^2)
  have km:Measurable K:=by dsimp [K]; fun_prop
  have kb(w):|K w|≤1:=by dsimp [K];rw [abs_of_pos (exp_pos _)];apply exp_le_one_iff.mpr;exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr cp.le) (sq_nonneg _)
  have ki:=int_bdd (ρ.prod ρ) km kb
  have major (y v:ℝ) (hy:y∈Set.Icc 0 u) (hv:v∈Set.Icc 0 u) :
      (∫x,J x (y,v) ∂μ)≤K (y,v):=by
    let A:=fun (a:ℝ) x=>cos (a*(X x-z))
    have ai(a):Integrable (A a) μ:=int_bdd μ (Real.continuous_cos.measurable.comp (measurable_const.mul (xm.sub_const _))) (V:=1) (fun x=>abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)
    have id(x):J x (y,v)=(A (v+y) x + A (v-y) x)/2:=by
      dsimp [J,F,A];rw [add_mul,sub_mul,cos_add,cos_sub];ring
    simp_rw [id];rw [integral_div,integral_add (ai _) (ai _)]
    have b1:=band z (v+y) (abs_le.mpr ⟨by linarith only [hy.1,hv.1,tp],by linarith only [hy.2,hv.2,ut]⟩)
    have b2:=band z (v-y) (abs_le.mpr ⟨by linarith only [hy.2,hv.1,ut,up],by linarith only [hy.1,hv.2,ut,up]⟩)
    have de:exp (-c*(v+y)^2)≤K (y,v):=by
      dsimp only [K];apply exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left (by nlinarith [mul_nonneg hy.1 hv.1]: (v-y)^2≤(v+y)^2) (by linarith)
    change ((∫x,cos ((v+y)*(X x-z)) ∂μ)+(∫x,cos ((v-y)*(X x-z)) ∂μ))/2≤exp (-c*(v-y)^2)
    dsimp only [K] at de;linarith only [b1,b2,de]
  have mm:(∫x,H x^2 ∂μ)≤∫w,K w ∂(ρ.prod ρ):=by
    rw [rep];apply integral_mono_ae ji.integral_prod_right ki
    change ∀ᵐ w ∂ρ.prod ρ, (∫x,J x w ∂μ)≤K w
    rw [Measure.ae_prod_iff_ae_ae]
    · filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=u))] with y hy
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=0) (b:=u))] with v hv
      exact major y v hy hv
    · exact measurableSet_le jm.stronglyMeasurable.integral_prod_left'.measurable km
  have point(y:ℝ):(∫v,K (y,v) ∂ρ)≤sqrt (π/c):=by
    let G:=fun v:ℝ=>exp (-c*v^2)
    have trans:(∫v:ℝ,G (v+(-y)))=∫v:ℝ,G v:=by exact integral_add_right_eq_self G (-y)
    have trI:Integrable (fun v:ℝ=>G (v+(-y))) volume:=by
      exact ((measurePreserving_add_right volume (-y)).integrable_comp (integrable_exp_neg_mul_sq cp).aestronglyMeasurable).mpr (integrable_exp_neg_mul_sq cp)
    calc (∫v,K (y,v) ∂ρ) ≤ ∫v:ℝ,G (v+(-y)) := by exact setIntegral_le_integral trI (ae_of_all _ fun _=>(exp_pos _).le)
         _ = _ := trans.trans (integral_gaussian _)
  have upper:(∫w,K w ∂(ρ.prod ρ))≤u*sqrt (π/c):=by
    rw [integral_prod K ki];have e:=integral_mono ki.integral_prod_left (integrable_const _) point
    simpa [integral_const,mass] using e
  have b:=lower.trans (mm.trans upper)
  have ui:u*(h+2/T)=1:=inv_mul_cancel₀ hp.ne'
  apply le_of_mul_le_mul_left (a:=u^2) _ (sq_pos_of_pos up)
  have eq:u^2*(4*sqrt (π/c)*(h+2/T))=4*(u*sqrt (π/c)):=by linear_combination 4*u*sqrt (π/c)*ui
  nlinarith only [b,eq]

end OrdinaryWildThreeHalves
end
noncomputable section
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators ENNReal NNReal Topology
namespace OrdinaryWildThreeHalves

-- OrdinaryWildThreeHalves.lean, lines 1827 to 1855
/-- The Taylor envelope depends exponentially only on the real tilt. In particular
the imaginary frequency is unrestricted. -/
theorem complex_quadratic_remainder (z : ℂ) :
    ‖Complex.exp z - (1 + z + z^2/2)‖ ≤
      (4+Real.exp 1)*Real.exp |z.re| *‖z‖^3 := by
  have ep : 1 ≤ Real.exp |z.re| := Real.one_le_exp (abs_nonneg _)
  have en := Real.exp_pos (1:ℝ)
  by_cases small : ‖z‖≤1
  · have h := Complex.norm_exp_sub_sum_le_norm_mul_exp z 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at h
    have prodH := mul_le_mul_of_nonneg_left ep (show 0≤4+Real.exp 1 by positivity)
    have H : Real.exp ‖z‖ ≤ (4+Real.exp 1)*Real.exp |z.re| :=
      (Real.exp_le_exp.mpr small).trans (by linarith only [prodH])
    exact h.trans (by nlinarith only [mul_le_mul_of_nonneg_left H (pow_nonneg (norm_nonneg z) 3)])
  · have one : 1 ≤ ‖z‖ := le_of_not_ge small
    have a : 1 ≤ ‖z‖^3 := one_le_pow₀ one
    have b : ‖z‖ ≤ ‖z‖^3 := by simpa using pow_le_pow_right₀ one (by decide : 1≤3)
    have c : ‖z‖^2 ≤ ‖z‖^3 := pow_le_pow_right₀ one (by decide)
    have H : ‖1+z+z^2/2‖ ≤ 1+‖z‖+‖z‖^2/2 := by
      calc
        _ ≤ ‖(1:ℂ)+z‖+‖z^2/2‖ := norm_add_le _ _
        _ ≤ _ := by rw [norm_div,norm_pow]; norm_num; simpa using norm_add_le (1:ℂ) z
    have f : ‖Complex.exp z‖ ≤ Real.exp |z.re| := by
      rw [Complex.norm_exp]; exact Real.exp_le_exp.mpr (le_abs_self _)
    have e1 := mul_le_mul_of_nonneg_left a (Real.exp_nonneg |z.re|)
    have e2 := mul_le_mul_of_nonneg_right ep (pow_nonneg (norm_nonneg z) 3)
    apply (norm_sub_le ..).trans
    nlinarith only [e1,e2,H,f,a,b,c,mul_nonneg en.le
      (mul_nonneg (Real.exp_nonneg |z.re|) (pow_nonneg (norm_nonneg z) 3))]
end OrdinaryWildThreeHalves
end

-- OrdinaryWildThreeHalves.lean, lines 14436 to 14585
section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

def scatterSign (b:Bool):ℝ:=if b then 1 else -1
def scatterCenter (B t:ℝ) (b:Bool) (j:ℕ):ℝ:=min (B^2) (max (1/2) (1+scatterSign b*j/t))
def scatterBeta (B t:ℝ) (b:Bool) (j:ℕ):ℝ:=t/sqrt (scatterCenter B t b j)

theorem scatter_parameters {B t:ℝ} (bt:1≤B) (tp:0<t) (b:Bool) (j:ℕ):
    1/2≤scatterCenter B t b j ∧ scatterCenter B t b j≤B^2 ∧
    0<scatterBeta B t b j ∧ scatterBeta B t b j≤2*t ∧ t/B≤scatterBeta B t b j:=by
  let q:=scatterCenter B t b j
  have bp:0<B:=lt_of_lt_of_le zero_lt_one bt
  have ql:1/2≤q:=le_min (by nlinarith only [sq_nonneg (B-1),bt]) (le_max_left ..)
  have qu:q≤B^2:=min_le_left ..;have qp:0<q:=lt_of_lt_of_le (by norm_num) ql
  have sq:=sq_sqrt qp.le;have sn:=sqrt_nonneg q
  have slo:1/2≤sqrt q:=by nlinarith only [sq,sn,ql,sq_nonneg (sqrt q-1/2)]
  have shi:sqrt q≤B:=by rw [←sqrt_sq bp.le];exact sqrt_le_sqrt qu
  exact ⟨ql,qu,div_pos tp (sqrt_pos.mpr qp),(div_le_iff₀ (sqrt_pos.mpr qp)).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left slo tp.le]),
      div_le_div_of_nonneg_left tp.le (sqrt_pos.mpr qp) shi⟩

/-- Scatter grid with a radial index and a sign. The index guarantees a
geometric penalty for both upward and downward deviations from one. -/
theorem scatter_grid_covers {B t Q:ℝ} (tp:0<t) (ql:1/2≤Q) (qu:Q≤B^2):
    ∃(b:Bool)(j:ℕ), |t*(Q-scatterCenter B t b j)|≤1 ∧ (j:ℝ)≤scatterSign b*t*(Q-1):=by
  let b:Bool:=decide (1≤Q)
  let j:=⌊t*|Q-1|⌋₊
  have low:(j:ℝ)≤t*|Q-1|:=Nat.floor_le (mul_nonneg tp.le (abs_nonneg _))
  have high:t*|Q-1|≤(j:ℝ)+1:=(Nat.lt_floor_add_one _).le
  have sign:scatterSign b*(Q-1)=|Q-1|:=by
    by_cases a:1≤Q
    · simp [b,scatterSign,a,abs_of_nonneg (sub_nonneg.mpr a)]
    · simp [b,scatterSign,a,abs_of_neg (sub_neg.mpr (lt_of_not_ge a))]
  let x:=1+scatterSign b*j/t
  have dx: |t*(Q-x)|≤1:=by
    have form:t*(Q-x)=t*(Q-1)-scatterSign b*j:=by dsimp only [x];field_simp;ring
    rw [form];by_cases a:1≤Q
    · simp only [abs_of_nonneg (sub_nonneg.mpr a)] at low high
      have sb:scatterSign b=1:=by simp [b,scatterSign,a]
      rw [sb,one_mul,abs_le];constructor <;> linarith only [low,high]
    · simp only [abs_of_neg (sub_neg.mpr (lt_of_not_ge a))] at low high
      have sb:scatterSign b= -1:=by simp [b,scatterSign,a]
      rw [sb,neg_one_mul,abs_le];constructor <;> linarith only [low,high]
  have clamp:|Q-scatterCenter B t b j|≤|Q-x|:=by
    change |Q-min (B^2) (max (1/2) x)|≤_
    by_cases h:x≤1/2
    · rw [max_eq_left h,min_eq_right (ql.trans qu),abs_of_nonneg (sub_nonneg.mpr ql),abs_of_nonneg (sub_nonneg.mpr (h.trans ql))];linarith
    · rw [max_eq_right (le_of_not_ge h)]
      by_cases g:B^2≤x
      · rw [min_eq_left g,abs_of_nonpos (sub_nonpos.mpr qu),abs_of_nonpos (sub_nonpos.mpr (qu.trans g))];linarith
      · rw [min_eq_right (le_of_not_ge g)]
  refine ⟨b,j,?_,?_⟩
  · rw [abs_mul] at dx ⊢;exact (mul_le_mul_of_nonneg_left clamp (abs_nonneg _)).trans dx
  · rw [mul_right_comm,sign,mul_comm];exact low

theorem scatter_tangent_lower {B t Q S:ℝ} (bt:1≤B) (tp:0<t) (b:Bool) (j:ℕ)
    (qp:0≤Q) (band:|t*(Q-scatterCenter B t b j)|≤1) (hit:t*sqrt Q≤S):
    t^2/2-2≤scatterBeta B t b j*(S-scatterBeta B t b j*Q/2):=by
  let q:=scatterCenter B t b j
  let β:=scatterBeta B t b j
  have par:=scatter_parameters bt tp b j
  have ql:1/2≤q:=par.1;have pos:0<q:=lt_of_lt_of_le (by norm_num) ql
  have sp:0<sqrt q:=sqrt_pos.mpr pos;have bp:0<β:=par.2.2.1
  have ce:β*sqrt q=t:=by dsimp [β,scatterBeta,q];exact div_mul_cancel₀ _ sp.ne'
  have fac:|β*(sqrt Q-sqrt q)|≤2:=by
    have eq:(β*(sqrt Q-sqrt q))*(sqrt q*(sqrt Q+sqrt q))=t*(Q-q):=by
      calc _ = (β*sqrt q)*((sqrt Q)^2-(sqrt q)^2):=by ring
           _ = _:=by rw [ce,sq_sqrt qp,sq_sqrt pos.le]
    have low:1/2≤sqrt q*(sqrt Q+sqrt q):=by nlinarith only [ql,sq_sqrt pos.le,mul_nonneg sp.le (sqrt_nonneg Q)]
    have am:=congrArg abs eq;rw [abs_mul,abs_of_nonneg (lt_of_lt_of_le (by norm_num:0<(1/2:ℝ)) low).le] at am
    have bd:=mul_le_mul_of_nonneg_left low (abs_nonneg (β*(sqrt Q-sqrt q)));linarith only [bd,am,band]
  have sqb:=pow_le_pow_left₀ (abs_nonneg _) fac 2
  rw [sq_abs] at sqb
  have full:β*(t*sqrt Q-β*Q/2)=t^2/2-(β*(sqrt Q-sqrt q))^2/2:=by
    rw [←ce];linear_combination (β^2/2)*(sq_sqrt qp)
  calc
    _ ≤ β*(t*sqrt Q-β*Q/2):=by rw [full];linarith only [sqb]
    _ ≤ _:=mul_le_mul_of_nonneg_left (sub_le_sub_right hit _) bp.le
end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

theorem tilted_event_pricing {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (g:Ω→ℝ) (b:ℝ) (E:Set Ω) (em:MeasurableSet E) (gi:Integrable (fun x=>exp (g x)) μ)
    (lo:∀x∈E,b≤g x):
    μ.real E≤(∫x,exp (g x) ∂μ)*exp (-b)*(μ.tilted g).real E:=by
  let Z:=∫x,exp (g x) ∂μ
  have zp:0<Z:=integral_exp_pos gi
  have q:(μ.tilted g).real E=(∫x in E,exp (g x) ∂μ)/Z:=by
    dsimp only [Measure.real];rw [tilted_apply_eq_ofReal_integral' _ em,integral_div,ENNReal.toReal_ofReal (by positivity)]
  have p:=integral_mono_ae (μ:=μ.restrict E) (integrable_const (exp b)) gi.integrableOn
    ((ae_restrict_mem em).mono fun x hx=>exp_le_exp.mpr (lo x hx))
  rw [setIntegral_const,smul_eq_mul] at p
  change μ.real E≤Z*exp (-b)*(μ.tilted g).real E
  rw [q,Real.exp_neg]
  calc μ.real E≤(∫x in E,exp (g x) ∂μ)/exp b:=(le_div_iff₀ (exp_pos _)).mpr p
       _ = _:=by field_simp;ring

def geomConstant:ℝ:=(1-exp (-1))⁻¹

theorem geometric_union {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsFiniteMeasure μ]
    (E:Set Ω) (parts:ℕ→Set Ω) (cover:E⊆⋃k,parts k) {C:ℝ} (cp:0≤C)
    (bound:∀k,μ.real (parts k)≤C*(exp (-1))^k):μ.real E≤C*geomConstant:=by
  have ep:exp (-1)<1:=exp_lt_one_iff.mpr (by norm_num)
  have sm:Summable (fun k:ℕ=>C*(exp (-1))^k):=(summable_geometric_of_lt_one (exp_pos _).le ep).mul_left C
  have h:μ E≤ENNReal.ofReal (C*geomConstant):=by
    calc _ ≤ μ (⋃k,parts k):=measure_mono cover
         _ ≤ ∑' k,μ (parts k):=measure_iUnion_le _
         _ ≤ ∑' k,ENNReal.ofReal (C*(exp (-1))^k):=by
           apply ENNReal.tsum_le_tsum;intro k;exact (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm.le.trans (ENNReal.ofReal_le_ofReal (bound k))
         _ = _:=by rw [←ENNReal.ofReal_tsum_of_nonneg (fun k=>mul_nonneg cp (pow_nonneg (exp_nonneg _) k)) sm,tsum_mul_left,tsum_geometric_of_lt_one (exp_pos _).le ep];rfl
  have zn:0≤C*geomConstant:=mul_nonneg cp (inv_nonneg.mpr (sub_nonneg.mpr ep.le))
  simpa only [ENNReal.toReal_ofReal zn] using ENNReal.toReal_mono ENNReal.ofReal_ne_top h

/-- Sum consecutive intervals in βU. The log density may contain an extra
scatter tilt which is bounded below on the event, including discrete laws. -/
theorem tilted_tail_on_subset {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (g U:Ω→ℝ) (um:Measurable U) (E:Set Ω) (em:MeasurableSet E)
    {β A K H:ℝ} (bp:0<β) (hn:0≤H) (gi:Integrable (fun x=>exp (g x)) μ)
    (above:∀x∈E,A≤β*U x) (lo:∀x∈E,β*U x+K≤g x)
    (small:∀z,(μ.tilted g).real {x | |U x-z|≤1/β}≤H):
    μ.real E≤((∫x,exp (g x) ∂μ)*exp (-(A+K))*H)*geomConstant:=by
  let F:=fun k:ℕ=>E∩{x| (k:ℝ)≤β*U x-A ∧ β*U x-A≤(k:ℝ)+1}
  let Q:=μ.tilted g
  haveI:IsProbabilityMeasure Q:=isProbabilityMeasure_tilted gi
  have cover:E⊆⋃k,F k:=by
    intro x hx;apply mem_iUnion.mpr
    exact ⟨⌊β*U x-A⌋₊,hx,Nat.floor_le (sub_nonneg.mpr (above x hx)),(Nat.lt_floor_add_one _).le⟩
  apply geometric_union μ E F cover (mul_nonneg (mul_nonneg (integral_exp_pos gi).le (exp_nonneg _)) hn)
  intro k
  have v:Measurable (fun x=>β*U x-A):=(measurable_const.mul um).sub_const _
  have m:MeasurableSet (F k):=em.inter ((measurableSet_le measurable_const v).inter (measurableSet_le v measurable_const))
  have cost:=tilted_event_pricing μ g (A+K+k) (F k) m gi (fun x hx=>by linarith only [lo x hx.1,hx.2.1])
  have incl:F k⊆{x | |U x-(A+k)/β|≤1/β}:=by
    intro x hx
    have id:β*(U x-(A+k)/β)=β*U x-A-k:=by field_simp;ring
    change |U x - (A+(k:ℝ))/β| ≤ 1/β;apply (le_div_iff₀ bp).mpr
    rw [mul_comm,←abs_of_nonneg bp.le,←abs_mul,abs_of_nonneg bp.le,id];exact abs_le.mpr ⟨by linarith only [hx.2.1],by linarith only [hx.2.2]⟩
  have q:Q.real (F k)≤H:=(measureReal_mono incl).trans (small _)
  apply cost.trans ((mul_le_mul_of_nonneg_left q (mul_nonneg (integral_exp_pos gi).le (exp_nonneg _))).trans_eq ?_)
  rw [neg_add,exp_add,show exp (-(k:ℝ))=(exp (-1))^k by rw [←Real.exp_nat_mul];congr 1;ring];ring
end OrdinaryWildThreeHalves
end

-- OrdinaryWildThreeHalves.lean, lines 15424 to 16152
section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves
def scatterLogTilt {Ω:Type*} (S Q:Ω→ℝ) (β γ:ℝ) (x:Ω):ℝ:=
  β*(S x-β*Q x/2)+γ*(Q x-1)

/-- Integration over both the linear and the variance grids costs an absolute
constant. The law can be discrete. -/
theorem scatter_upper_tail {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (S Q:Ω→ℝ) (sm:Measurable S) (qm:Measurable Q) {B t Z H:ℝ}
    (bt:1≤B) (tp:0<t) (zp:0≤Z) (hp:0≤H)
    (tilts:∀β γ:ℝ, 0<β→β≤2*t→t/B≤β→|γ|≤t→
      let g:=scatterLogTilt S Q β γ
      Integrable (fun x=>exp (g x)) μ ∧ (∫x,exp (g x) ∂μ)≤Z ∧
      ∀z,(μ.tilted g).real {x | |(S x-β*Q x/2)-z|≤1/β}≤H):
    μ.real {x|1/2≤Q x ∧ Q x≤B^2 ∧ t*sqrt (Q x)≤S x} ≤
       2*geomConstant^2*exp 2*Z*exp (-(t^2)/2)*H:=by
  let E:=fun (b:Bool)(j:ℕ)=>{x|1/2≤Q x ∧ Q x≤B^2 ∧ t*sqrt (Q x)≤S x ∧
        |t*(Q x-scatterCenter B t b j)|≤1 ∧ (j:ℝ)≤scatterSign b*t*(Q x-1)}
  let W:=Z*exp (-(t^2)/2+2)*H*geomConstant
  have gn:0≤geomConstant:=inv_nonneg.mpr (sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num)))
  have wn:0≤W:=mul_nonneg (mul_nonneg (mul_nonneg zp (exp_nonneg _)) hp) gn
  have cost(b:Bool)(j:ℕ):μ.real (E b j)≤W*(exp (-1))^j:=by
    let β:=scatterBeta B t b j
    let γ:=scatterSign b*t
    have par:=scatter_parameters bt tp b j
    have γn:|γ|≤t:=by cases b <;> simp [γ,scatterSign,abs_of_pos tp]
    have z:=tilts β γ par.2.2.1 par.2.2.2.1 par.2.2.2.2 γn
    let g:=scatterLogTilt S Q β γ
    let U:=fun x=>S x-β*Q x/2
    have um:Measurable U:=sm.sub ((measurable_const.mul qm).div_const _)
    have em:MeasurableSet (E b j):=(measurableSet_le measurable_const qm).inter ((measurableSet_le qm measurable_const).inter
      ((measurableSet_le (measurable_const.mul (Real.continuous_sqrt.measurable.comp qm)) sm).inter
       ((measurableSet_le (measurable_const.mul (qm.sub_const _)).abs measurable_const).inter
        (measurableSet_le measurable_const (measurable_const.mul (qm.sub_const _))))))
    have low(x)(hx:x∈E b j):t^2/2-2≤β*U x:=
      scatter_tangent_lower bt tp b j (le_trans (by norm_num) hx.1) hx.2.2.2.1 hx.2.2.1
    have lb(x)(hx:x∈E b j):β*U x+j≤g x:=add_le_add_left hx.2.2.2.2 _
    have c:=tilted_tail_on_subset μ g U um (E b j) em par.2.2.1 hp z.1 low lb z.2.2
    refine c.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
       (mul_le_mul_of_nonneg_right z.2.1 (exp_nonneg _)) hp) gn).trans_eq ?_)
    have eq:exp (-(t^2/2-2+(j:ℝ)))=exp (-(t^2)/2+2)*(exp (-1))^j:=by
      rw [←Real.exp_nat_mul,←Real.exp_add];congr 1;ring
    rw [eq];dsimp only [W];ring
  let R:=fun (b:Bool)=>⋃j,E b j
  have one(b):μ.real (R b)≤W*geomConstant:=geometric_union μ (R b) (E b) Subset.rfl wn (cost b)
  have sub:{x|1/2≤Q x ∧ Q x≤B^2 ∧ t*sqrt (Q x)≤S x}⊆R true∪R false:=by
    intro x hx
    obtain ⟨b,j,c,l⟩:=scatter_grid_covers tp hx.1 hx.2.1
    have w:x∈R b:=mem_iUnion.mpr ⟨j,hx.1,hx.2.1,hx.2.2,c,l⟩
    cases b <;> tauto
  refine (measureReal_mono sub).trans ((measureReal_union_le _ _).trans ((add_le_add (one true) (one false)).trans_eq ?_))
  dsimp only [W];rw [Real.exp_add];ring
end OrdinaryWildThreeHalves
end


section
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

def boundedScatter {n:ℕ} (B:ℝ) (d:Vec n) (w:Vec n):ℝ:=∑i,(d i*cut B (w i))^2

theorem weighted_low_scatter {n:ℕ} (ν:ProbabilityMeasure ℝ) {t B:ℝ} (d:Vec n)
    (wgt:weightClass ν B) (bt:1≤B) (tp:0<t) (unit:(∑i,(d i)^2)=1)
    (leverage:∀i,t*|d i| *(1+B)^2≤1/8):
    (sample ν n).real {w|boundedScatter B d w≤1/2}≤exp (-(t^2)):=by
  let Q:=boundedScatter B d
  let μ:Measure ℝ:=ν
  let f:=fun w=>1-(cut B w)^2
  let K:=1+B^2
  let z:=fun i:Fin n=>4*t^2*(d i)^2
  let g:=fun i w=>z i*f w
  have bn:0≤B:=zero_le_one.trans bt
  have Kp:0<K:=by dsimp only [K];positivity
  have fm:Measurable f:=measurable_const.sub ((cut_measurable B).pow_const _)
  have fc(w):|f w|≤K:=by
    have h:=pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap bn w) 2
    dsimp only [f,K];rw [sq_abs] at h
    rw [abs_le];constructor <;> nlinarith only [h,sq_nonneg (cut B w),sq_nonneg B]
  have fi:=int_bdd μ fm fc
  have ci:Integrable (fun w=>(cut B w)^2) μ:=int_bdd μ ((cut_measurable _).pow_const 2)
    (fun w=> by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap bn w) 2)
  have zero:(∫w,f w ∂μ)=0:=by
    change (∫w,1-(cut B w)^2 ∂μ)=0
    rw [integral_sub (integrable_const _) ci,integral_const,measureReal_univ_eq_one,one_smul]
    have eq:(∫w,(cut B w)^2 ∂μ)=(∫w,w^2 ∂μ):=by apply integral_congr_ae;filter_upwards [wgt.2.2] with w hw;simp [cut,hw]
    rw [eq,wgt.2.1];ring
  have zpos(i):0≤z i:=by dsimp only [z];positivity
  have lk(i):t*|d i| *K≤1/8:=by
    apply le_trans _ (leverage i);apply mul_le_mul_of_nonneg_left _ (mul_nonneg tp.le (abs_nonneg _))
    dsimp only [K];nlinarith only [bn]
  have sk(i):(z i*K)^2≤t^2*(d i)^2:=by
    have r:=pow_le_pow_left₀ (mul_nonneg (mul_nonneg tp.le (abs_nonneg _)) Kp.le) (lk i) 2
    simp only [mul_pow,sq_abs] at r
    have h:=mul_le_mul_of_nonneg_right r (show 0≤16*t^2*(d i)^2 by positivity)
    change (4*t^2*(d i)^2*K)^2≤_
    calc _ ≤ (1/8:ℝ)^2*(16*t^2*(d i)^2):=by convert h using 1; ring
         _ ≤ _:=by nlinarith only [mul_nonneg (sq_nonneg t) (sq_nonneg (d i))]
  have small(i):z i*K≤1:=by
    have K1:1≤K:=by dsimp only [K];linarith only [sq_nonneg B]
    have td:t*|d i|≤1/8:=(le_mul_of_one_le_right (mul_nonneg tp.le (abs_nonneg _)) K1).trans (lk i)
    have a:=mul_le_mul td (lk i) (mul_nonneg (mul_nonneg tp.le (abs_nonneg _)) Kp.le) (by norm_num : (0:ℝ)≤1/8)
    have eq:t*|d i| *(t*|d i| *K)=t^2*(d i)^2*K:=by rw [←sq_abs (d i)];ring
    rw [eq] at a
    calc z i*K = 4*(t^2*(d i)^2*K):=by dsimp only [z];ring
         _ ≤ 4*((1/8:ℝ)*(1/8)):=mul_le_mul_of_nonneg_left a (by norm_num)
         _ ≤ 1:=by norm_num
  have bounded(i)(w):|g i w|≤1:=by dsimp only [g];rw [abs_mul,abs_of_nonneg (zpos i)];exact (mul_le_mul_of_nonneg_left (fc w) (zpos i)).trans (small i)
  have row(i):(∫w,exp (g i w) ∂μ)≤exp (t^2*(d i)^2):=by
    have ei:=int_bdd μ (measurable_const.mul fm).exp (fun w=>show |exp (g i w)|≤exp 1 by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (bounded i w)))
    have lin:Integrable (fun w=>1+z i*f w) μ:=(integrable_const _).add (fi.const_mul _)
    have est:=integral_mono ei (lin.add (integrable_const ((z i*K)^2)))
      (fun w=>show exp (g i w)≤1+z i*f w+(z i*K)^2 by
        have rem:=(le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (bounded i w))
        have c:|g i w|≤z i*K:=by dsimp only [g];rw [abs_mul,abs_of_nonneg (zpos _)];exact mul_le_mul_of_nonneg_left (fc _) (zpos _)
        have v:=pow_le_pow_left₀ (abs_nonneg _) c 2;rw [sq_abs] at v
        dsimp only [g] at *;linarith only [rem,v])
    change (∫w,exp (g i w) ∂μ)≤∫w,1+z i*f w+(z i*K)^2 ∂μ at est
    rw [integral_add lin (integrable_const _),integral_add (integrable_const _) (fi.const_mul _),integral_const_mul,zero,
      integral_const,integral_const,measureReal_univ_eq_one,one_smul,one_smul,mul_zero,add_zero] at est
    exact (show (∫w,exp (g i w) ∂μ)≤t^2*(d i)^2+1 by linarith only [est,sk i]).trans (Real.add_one_le_exp _)
  let G:=fun w:Vec n=>∑i,g i (w i)
  have Gm:Measurable G:=Finset.measurable_sum _ fun i _=>measurable_const.mul (fm.comp (measurable_pi_apply i))
  have gi:Integrable (fun w=>exp (G w)) (sample ν n):=by
    apply int_bdd _ Gm.exp
    intro w;rw [abs_of_pos (exp_pos _)];apply exp_le_exp.mpr
    exact (Finset.sum_le_sum (s:=univ) fun i _=>(le_abs_self _).trans (bounded i (w i)))
  have prod:(∫w,exp (G w) ∂sample ν n)≤exp (t^2):=by
    let ms:=fun _:Fin n=>(⟨μ⟩:MeasureSpace ℝ)
    have iid:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ) (fun i w=>exp (g i w)) ms (fun _=>inferInstanceAs (SigmaFinite μ))
    change (∫w,∏i,exp (g i (w i)) ∂sample ν n)=∏i,∫w,exp (g i w) ∂μ at iid
    dsimp only [G];simp only [Real.exp_sum];rw [iid]
    apply (Finset.prod_le_prod (fun i _=>integral_nonneg fun w=>(exp_pos _).le) (fun i _=>row i)).trans_eq
    rw [←Real.exp_sum,←Finset.mul_sum,unit,mul_one]
  let E:={w|Q w≤1/2}
  have qm:Measurable Q:=by dsimp only [Q,boundedScatter];apply Finset.measurable_sum;intro i _;exact (measurable_const.mul ((cut_measurable _).comp (measurable_pi_apply i))).pow_const _
  have cost:=tilted_event_pricing (sample ν n) G (2*t^2) E (measurableSet_le qm measurable_const) gi (by
    intro w hw
    have id:G w=4*t^2*(1-Q w):=by
      dsimp only [G,Q,z,g,f,boundedScatter]
      calc _ = (4*t^2)*((∑i,(d i)^2)-(∑i,(d i*cut B (w i))^2)):=by
             rw [←Finset.sum_sub_distrib,Finset.mul_sum];apply Finset.sum_congr rfl;intro i _;ring
           _ = _:=by rw [unit]
    rw [id];change Q w≤1/2 at hw;nlinarith only [mul_le_mul_of_nonneg_left hw (sq_nonneg t)])
  haveI:IsProbabilityMeasure ((sample ν n).tilted G):=isProbabilityMeasure_tilted gi
  have hh:=measureReal_le_one (μ:=((sample ν n).tilted G)) (s:=E)
  apply (cost.trans (mul_le_of_le_one_right (mul_nonneg (integral_exp_pos gi).le (exp_nonneg _)) hh)).trans
  apply (mul_le_mul_of_nonneg_right prod (exp_nonneg _)).trans_eq
  rw [←Real.exp_add];congr 1;ring
end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- The squared normalized Fourier modulus of a bounded tilt of a locally
bi-Lipschitz scalar multiplier. The original multiplier may have atoms. -/
theorem nonlinear_multiplier_damping (ν:ProbabilityMeasure ℝ) {B u D:ℝ}
    (weights:weightClass ν B) (f g:ℝ→ℝ) (fm:Measurable f) (gm:Measurable g)
    (cap:∀w,|g w|≤D)
    (freq:∀x y,|x|≤B→|y|≤B→|u*(f x-f y)|≤π)
    (lower:∀x y,|x|≤B→|y|≤B→|x-y|≤2*|f x-f y|):
    ((∫w,exp (g w)*cos (u*f w) ∂(ν:Measure ℝ))^2+(∫w,exp (g w)*sin (u*f w) ∂(ν:Measure ℝ))^2)/
      (∫w,exp (g w) ∂(ν:Measure ℝ))^2≤1-(1/π^2)*exp (-4*D)*u^2:=by
  let μ : Measure ℝ := ν
  haveI : IsProbabilityMeasure μ := ν.2
  let U := exp D
  let L := exp (-D)
  let W := fun w : ℝ => exp (g w)
  let C := fun w : ℝ => W w * cos (u*f w)
  let S := fun w : ℝ => W w * sin (u*f w)
  have wp (w : ℝ) : 0 < W w := exp_pos _
  have lp : 0 < L := exp_pos _
  have up : 0 < U := exp_pos _
  have Zbound : ∀ᵐ w ∂μ, L ≤ W w ∧ W w ≤ U := by
    filter_upwards [weights.2.2] with w hw
    exact ⟨exp_le_exp.mpr (abs_le.mp (cap w)).1,exp_le_exp.mpr (abs_le.mp (cap w)).2⟩
  have im : Integrable (fun w : ℝ => w) μ := (integrable_const B).mono'
    measurable_id.aestronglyMeasurable weights.2.2
  have im₂ : Integrable (fun w : ℝ => w^2) μ := by
    apply (integrable_const (B^2)).mono' (by fun_prop)
    filter_upwards [weights.2.2] with w hw
    simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg w),sq_abs] using
      pow_le_pow_left₀ (abs_nonneg w) hw 2
  have iW : Integrable W μ := by
    apply (integrable_const U).mono' (show Measurable W by exact gm.exp).aestronglyMeasurable
    filter_upwards [Zbound] with w hw
    simpa only [Real.norm_eq_abs,abs_of_pos (wp w)] using hw.2
  have iC : Integrable C μ := by
    apply (integrable_const U).mono' (show Measurable C by dsimp [C,W];fun_prop).aestronglyMeasurable
    filter_upwards [Zbound] with w hw
    change |W w*cos (u*f w)| ≤ U
    rw [abs_mul,abs_of_pos (wp w)]
    exact (mul_le_of_le_one_right (wp w).le (abs_cos_le_one _)).trans hw.2
  have iS : Integrable S μ := by
    apply (integrable_const U).mono' (show Measurable S by dsimp [S,W];fun_prop).aestronglyMeasurable
    filter_upwards [Zbound] with w hw
    change |W w*sin (u*f w)| ≤ U
    rw [abs_mul,abs_of_pos (wp w)]
    exact (mul_le_of_le_one_right (wp w).le (abs_sin_le_one _)).trans hw.2
  let Z := ∫ w, W w ∂μ
  have zl : L ≤ Z := by
    simpa [Z] using (integral_mono_ae (integrable_const (μ:=μ) L) iW (Zbound.mono fun _ h => h.1))
  have zu : Z ≤ U := by
    simpa [Z] using (integral_mono_ae iW (integrable_const (μ:=μ) U) (Zbound.mono fun _ h => h.2))
  let V := fun z : ℝ × ℝ => z.1^2*1 + 1*z.2^2 - 2*(z.1*z.2)
  have iV : Integrable V (μ.prod μ) :=
    ((im₂.mul_prod (integrable_const (1:ℝ))).add
      ((integrable_const (1:ℝ)).mul_prod im₂)).sub ((im.mul_prod im).const_mul 2)
  have iVal : (∫ z, V z ∂μ.prod μ) = 2 := by
    dsimp only [V]
    have af : Integrable (fun z : ℝ×ℝ => z.1^2*1+1*z.2^2) (μ.prod μ) :=
      (im₂.mul_prod (integrable_const (1:ℝ))).add ((integrable_const (1:ℝ)).mul_prod im₂)
    rw [integral_sub af ((im.mul_prod im).const_mul 2),
      integral_add (im₂.mul_prod (integrable_const (1:ℝ))) ((integrable_const (1:ℝ)).mul_prod im₂),
      integral_prod_mul (fun w : ℝ => w^2) (fun _ : ℝ => (1:ℝ)),
      integral_prod_mul (fun _ : ℝ => (1:ℝ)) (fun w : ℝ => w^2),
      integral_const_mul, integral_prod_mul (fun w : ℝ => w) (fun w : ℝ => w)]
    have h₁ : (∫ w, w ∂μ) = 0 := weights.1
    have h₂ : (∫ w, w^2 ∂μ) = 1 := weights.2.1
    simp [h₁,h₂]; norm_num
  let H := fun z : ℝ × ℝ => W z.1*W z.2 - C z.1*C z.2 - S z.1*S z.2
  have iH : Integrable H (μ.prod μ) :=
    ((iW.mul_prod iW).sub (iC.mul_prod iC)).sub (iS.mul_prod iS)
  let d := (2/π^2)*u^2*(L^2/4)
  have pi₁ : MeasurePreserving Prod.fst (μ.prod μ) μ := ⟨measurable_fst,by simp⟩
  have pi₂ : MeasurePreserving Prod.snd (μ.prod μ) μ := ⟨measurable_snd,by simp⟩
  have pt : ∀ᵐ z ∂μ.prod μ, d*V z ≤ H z := by
    filter_upwards [pi₁.quasiMeasurePreserving.ae weights.2.2,
      pi₂.quasiMeasurePreserving.ae weights.2.2, pi₁.quasiMeasurePreserving.ae Zbound,
      pi₂.quasiMeasurePreserving.ae Zbound] with z hx hy hW hW'
    have delta:|u*(f z.1-f z.2)|≤π:=freq z.1 z.2 hx hy
    have low:=lower z.1 z.2 hx hy
    have ls:=pow_le_pow_left₀ (abs_nonneg _) low 2
    rw [sq_abs,mul_pow,sq_abs] at ls
    have oscillate: (2/π^2)*((u*(z.1-z.2))^2/4)≤1-cos (u*(f z.1-f z.2)):=by
      have a:=cos_le_one_sub_mul_cos_sq delta
      have b:(u*(z.1-z.2))^2/4≤(u*(f z.1-f z.2))^2:=by nlinarith only [mul_le_mul_of_nonneg_left ls (sq_nonneg u)]
      linarith only [mul_le_mul_of_nonneg_left b (by positivity:0≤2/π^2),a]
    have pos:0≤(2/π^2)*((u*(z.1-z.2))^2/4):=by positivity
    have pp:L^2≤W z.1*W z.2:=by rw [sq];exact mul_le_mul hW.1 hW'.1 lp.le (wp _).le
    have hmul:=mul_le_mul pp oscillate pos (mul_nonneg (wp _).le (wp _).le)
    rw [show u*(f z.1-f z.2)=u*f z.1-u*f z.2 by ring,Real.cos_sub] at hmul
    dsimp only [d,V,H,C,S]
    linarith only [hmul, show (2/π^2)*u^2*(L^2/4)*(z.1^2*1+1*z.2^2-2*(z.1*z.2))=
      L^2*((2/π^2)*((u*(z.1-z.2))^2/4)) by ring,
      show W z.1*W z.2-(W z.1*cos (u*f z.1))*(W z.2*cos (u*f z.2))-
        (W z.1*sin (u*f z.1))*(W z.2*sin (u*f z.2)) =
        W z.1*W z.2*(1-(cos (u*f z.1)*cos (u*f z.2)+sin (u*f z.1)*sin (u*f z.2))) by ring]
  have bound := integral_mono_ae (iV.const_mul d) iH pt
  rw [integral_const_mul,iVal] at bound
  dsimp only [H] at bound
  have bf : Integrable (fun z : ℝ×ℝ => W z.1*W z.2-C z.1*C z.2) (μ.prod μ) :=
    (iW.mul_prod iW).sub (iC.mul_prod iC)
  rw [integral_sub bf (iS.mul_prod iS),
    integral_sub (iW.mul_prod iW) (iC.mul_prod iC),
    integral_prod_mul,integral_prod_mul,integral_prod_mul] at bound
  have zpos : 0<Z := lp.trans_le zl
  let c := (1/π^2)*exp (-4*D)*u^2
  have cn : 0 ≤ c := by dsimp only [c]; positivity
  have budget : c*Z^2 ≤ 2*d := by
    have eqn : exp (-4*D)*U^2 = L^2 := by
      dsimp only [U,L]
      rw [←Real.exp_nat_mul,←Real.exp_add,←Real.exp_nat_mul]
      congr 1; push_cast; ring
    apply le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zpos.le zu 2) cn)
    dsimp only [c,d]
    rw [show 1/π^2*exp (-4*D)*u^2*U^2 =
      (1/π^2)*u^2*(exp (-4*D)*U^2) by ring, eqn]
    ring_nf; rfl
  change ((∫ w, C w ∂μ)^2+(∫ w, S w ∂μ)^2)/Z^2 ≤ 1-c
  apply (div_le_iff₀ (pow_pos zpos 2)).mpr
  change d*2 ≤ Z*Z-(∫ w, C w ∂μ)*(∫ w, C w ∂μ)-(∫ w, S w ∂μ)*(∫ w, S w ∂μ) at bound
  nlinarith only [bound,budget]

end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

def levyRow (B β γ d w:ℝ):ℝ:=
  let x:=β*d*cut B w
  x - x^2/2 + γ*d^2*((cut B w)^2-1)

def levyScale (t B d:ℝ):ℝ:=t*|d| *(1+B)^2
def levyTaylor:ℝ:=8+27*(4+exp 1)*exp 1

theorem levy_local_calc {r x u:ℝ} (rn:0≤r) (rb:r≤1/8) (xc:|x|≤2*r) (uc:|u|≤r^2):
    let z:=x-x^2/2+u
    |z|≤3*r ∧ exp z≤1+x+u+levyTaylor*r^3:=by
  intro z
  have rr: r^2≤r/8:=by nlinarith only [mul_le_mul_of_nonneg_right rb rn]
  have x2:=pow_le_pow_left₀ (abs_nonneg _) xc 2
  rw [sq_abs] at x2
  have gap:|z-x|≤3*r^2:=by
    rw [show z-x=u-x^2/2 by dsimp [z];ring]
    have q:=abs_sub u (x^2/2)
    rw [abs_of_nonneg (by positivity:0≤x^2/2)] at q
    nlinarith only [q,uc,x2]
  have zc:|z|≤3*r:=by
    have q:=abs_add_le (z-x) x
    rw [sub_add_cancel] at q;linarith only [q,gap,xc,rr,rn]
  have h:=complex_quadratic_remainder (z:ℂ)
  have id: Complex.exp (z:ℂ)-(1+(z:ℂ)+(z:ℂ)^2/2)=(exp z-(1+z+z^2/2):ℝ):=by push_cast;rfl
  rw [id,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re] at h
  simp only [Real.norm_eq_abs] at h
  have h':= (le_abs_self _).trans h
  have prod:=mul_le_mul (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (show |z|≤1 by linarith only [zc,rb]))
    (show 0≤4+exp 1 by positivity)) (pow_le_pow_left₀ (abs_nonneg _) zc 3)
    (show 0≤|z|^3 by positivity) (show 0≤(4+exp 1)*exp 1 by positivity)
  have q:(z-x)*(z+x)≤3*r^2*(5*r):=by
    apply (le_abs_self _).trans
    rw [abs_mul]; exact mul_le_mul gap ((abs_add_le ..).trans (by linarith only [zc,xc])) (abs_nonneg _) (by positivity)
  refine ⟨zc,?_⟩
  have q':z^2/2 ≤ x^2/2+8*r^3:=by
    calc
      _ = x^2/2+(z-x)*(z+x)/2:=by ring
      _ ≤ x^2/2+(3*r^2*(5*r))/2:=add_le_add_left (div_le_div_of_nonneg_right q (by norm_num)) _
      _ ≤ _:=by nlinarith only [pow_nonneg rn 3]
  have hp:=h'.trans prod
  calc exp z ≤ 1+z+x^2/2+8*r^3+(4+exp 1)*exp 1*(3*r)^3:=by linarith only [hp,q']
       _ = _:=by dsimp only [z,levyTaylor];ring

theorem levy_row_bounds {t β γ B d:ℝ} (B1:1≤B) (t1:1≤t) (βcap:|β|≤2*t) (γcap:|γ|≤t)
    (small:levyScale t B d≤1/8) (w:ℝ):
    |levyRow B β γ d w|≤1 ∧
    exp (levyRow B β γ d w)≤1+β*d*cut B w+γ*d^2*((cut B w)^2-1)+levyTaylor*(levyScale t B d)^3:=by
  let r:=levyScale t B d
  let v:=cut B w
  have bn:0≤B:=by linarith
  have tn:0≤t:=by linarith
  have bv:|v|≤B:=abs_cut_cap bn _
  have b1:B≤(1+B)^2:=by nlinarith only [bn,sq_nonneg B]
  have rn:0≤r:=by dsimp [r,levyScale];positivity
  have xc:|β*d*v|≤2*r:=by
    rw [abs_mul,abs_mul]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right βcap (abs_nonneg _)) (bv.trans b1) (abs_nonneg _) (by positivity)).trans_eq ?_
    dsimp only [r,levyScale];ring
  have c2:|v^2-1|≤(1+B)^4:=by
    have q:=abs_sub (v^2) 1
    rw [abs_of_nonneg (sq_nonneg v),abs_one] at q
    have h:=pow_le_pow_left₀ (abs_nonneg _) bv 2
    rw [sq_abs] at h
    have x:1+B^2≤(1+B)^2:=by nlinarith only [bn]
    have bpow:1≤1+B:=by linarith
    exact q.trans ((by linarith only [h,x]: v^2+1≤(1+B)^2).trans (pow_le_pow_right₀ bpow (by decide)))
  have uc:|γ*d^2*(v^2-1)|≤r^2:=by
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg d)]
    have t':t≤t^2:=by nlinarith only [mul_le_mul_of_nonneg_right t1 tn]
    apply (mul_le_mul (mul_le_mul_of_nonneg_right (γcap.trans t') (sq_nonneg _)) c2 (abs_nonneg _) (by positivity)).trans_eq
    dsimp only [r,levyScale];rw [mul_pow,mul_pow,sq_abs];ring
  have out:=levy_local_calc rn small xc uc
  exact ⟨out.1.trans (by linarith only [small]),out.2⟩

theorem levy_moment {n:ℕ} (ν:ProbabilityMeasure ℝ) {B t β γ:ℝ} (weights:weightClass ν B)
    (B1:1≤B) (t1:1≤t) (βcap:|β|≤2*t) (γcap:|γ|≤t) (d:Vec n) (small:∀i,levyScale t B (d i)≤1/8):
    (∫w,exp (∑i,levyRow B β γ (d i) (w i)) ∂sample ν n)≤
       exp (levyTaylor*t^3*(1+B)^6*(∑i,|d i|^3)):=by
  let μ:Measure ℝ:=ν
  have bn:0≤B:=zero_le_one.trans B1
  have cm:Measurable (cut B):=cut_measurable _
  have ci:=int_bdd μ cm (abs_cut_cap bn)
  have ci2:Integrable (fun w=>(cut B w)^2) μ:=int_bdd μ (cm.pow_const _) (V:=B^2)
    (fun w=>by rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap bn w) 2)
  have cut0:(∫w,cut B w ∂μ)=0:= (integral_congr_ae (weights.2.2.mono (fun w hw=>show cut B w=w from if_pos hw))).trans weights.1
  have cut2:(∫w,(cut B w)^2 ∂μ)=1:=(integral_congr_ae (weights.2.2.mono (fun w hw=>show (cut B w)^2=w^2 by rw [cut,if_pos hw]))).trans weights.2.1
  let K:=fun i=>levyTaylor*levyScale t B (d i)^3
  let g:=fun i w=>levyRow B β γ (d i) w
  have e(i:Fin n):(∫w,exp (g i w) ∂μ)≤exp (K i):=by
    let wcap:=fun w=>levy_row_bounds B1 t1 βcap γcap (small i) w
    have gm:Measurable (g i):=by dsimp only [g,levyRow];fun_prop
    have ei:=int_bdd μ gm.exp (V:=exp 1) (fun w=>by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (wcap w).1))
    have Ai:Integrable (fun w=>1+β*d i*cut B w) μ:=(integrable_const (1:ℝ)).add (ci.const_mul _)
    have Bi:Integrable (fun w=>γ*(d i)^2*((cut B w)^2-1)) μ:=(ci2.sub (integrable_const _)).const_mul _
    have z:=integral_mono ei ((Ai.add Bi).add (integrable_const (K i))) (fun w=>(wcap w).2)
    change _ ≤ ∫w,(1+β*d i*cut B w+γ*(d i)^2*((cut B w)^2-1))+K i ∂μ at z
    have AB:Integrable (fun w=>1+β*d i*cut B w+γ*(d i)^2*((cut B w)^2-1)) μ:=Ai.add Bi
    rw [integral_add AB (integrable_const _),integral_add Ai Bi,
      integral_add (integrable_const _) (ci.const_mul _),integral_const_mul,cut0,integral_const_mul,integral_sub ci2 (integrable_const _),cut2] at z
    simp only [integral_const,measureReal_univ_eq_one,one_smul,mul_zero,add_zero,sub_self] at z
    exact z.trans ((add_comm ..).le.trans (Real.add_one_le_exp _))
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨μ⟩
  have iid:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ) (fun i w=>exp (g i w)) ms
    (fun _=>inferInstanceAs (SigmaFinite μ))
  simp_rw [Real.exp_sum];change (∫w,∏i,exp (g i (w i)) ∂sample ν n)≤_
  rw [show (∫w,∏i,exp (g i (w i)) ∂sample ν n)=∏i,∫w,exp (g i w) ∂μ from iid]
  apply (Finset.prod_le_prod (fun i _=>integral_nonneg fun _=>(exp_pos _).le) (fun i _=>e i)).trans_eq
  rw [←Real.exp_sum];congr 1;unfold K levyScale;rw [Finset.mul_sum];apply Finset.sum_congr rfl
  intro i _;ring
end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

def levyWave (g f:ℝ→ℝ) (v w:ℝ):ℂ:=(exp (g w):ℂ)*phase (v*f w)
def levyFourier (ν:ProbabilityMeasure ℝ) (g f:ℝ→ℝ) (v:ℝ):ℂ:=
  (∫w,levyWave g f v w ∂(ν:Measure ℝ))/(∫w,exp (g w) ∂(ν:Measure ℝ):ℝ)
def levyDecay:ℝ:=(1/π^2)*exp (-4)/2

theorem nonlinear_fourier_bound (ν:ProbabilityMeasure ℝ) {B v:ℝ}
    (weights:weightClass ν B) (f g:ℝ→ℝ) (fm:Measurable f) (gm:Measurable g)
    (cap:∀w,|g w|≤1) (freq:∀x y,|x|≤B→|y|≤B→|v*(f x-f y)|≤π)
    (low:∀x y,|x|≤B→|y|≤B→|x-y|≤2*|f x-f y|):
    ‖levyFourier ν g f v‖≤exp (-levyDecay*v^2):=by
  let μ:Measure ℝ:=ν
  let F:=levyWave g f v
  have fi:Integrable F μ:=by
    apply (integrable_const (exp 1)).mono' (show Measurable F by change Measurable (fun w=>((exp (g w):ℝ):ℂ)*Complex.exp (((v*f w:ℝ):ℂ)*Complex.I));fun_prop).aestronglyMeasurable
    apply ae_of_all;intro w
    change ‖(exp (g w):ℂ)*Complex.exp (((v*f w:ℝ):ℂ)*Complex.I)‖≤exp 1
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _),Complex.norm_exp_ofReal_mul_I,mul_one]
    exact exp_le_exp.mpr ((le_abs_self _).trans (cap _))
  have re:(∫w,F w ∂μ).re=∫w,exp (g w)*cos (v*f w) ∂μ:=by
    simpa only [F,levyWave,phase,RCLike.re_to_complex,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_re,zero_mul,sub_zero] using (integral_re fi).symm
  have im:(∫w,F w ∂μ).im=∫w,exp (g w)*sin (v*f w) ∂μ:=by
    simpa only [F,levyWave,phase,RCLike.im_to_complex,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.exp_ofReal_mul_I_im,zero_mul,add_zero] using (integral_im fi).symm
  have norm:‖levyFourier ν g f v‖^2=((∫w,exp (g w)*cos (v*f w) ∂μ)^2+
       (∫w,exp (g w)*sin (v*f w) ∂μ)^2)/(∫w,exp (g w) ∂μ)^2:=by
    change ‖(∫w,F w ∂μ)/(↑(∫w,exp (g w) ∂μ):ℂ)‖^2=_
    rw [norm_div,div_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs,Complex.sq_norm,Complex.normSq_apply,re,im];simp only [sq]
  have a:=norm.le.trans (nonlinear_multiplier_damping ν weights f g fm gm cap freq low)
  apply (sq_le_sq₀ (norm_nonneg _) (exp_nonneg _)).mp
  have h:=Real.add_one_le_exp (-(1/π^2)*exp (-4)*v^2)
  rw [show exp (-levyDecay*v^2)^2=exp ((-levyDecay*v^2)+(-levyDecay*v^2)) by rw [sq,Real.exp_add]];apply a.trans
  calc _ = -(1/π^2)*exp (-4)*v^2+1:=by ring
       _ ≤ _ := h.trans_eq (by congr 1;unfold levyDecay;ring)

theorem tilted_array_phase {n:ℕ} (ν:ProbabilityMeasure ℝ) (g f:Fin n→ℝ→ℝ) (u:Vec n):
    (∫w,phase (∑i,u i*f i (w i)) ∂(sample ν n).tilted (fun w=>∑i,g i (w i)))=
      ∏i,levyFourier ν (g i) (f i) (u i):=by
  rw [integral_tilted]
  let W:=fun w:Vec n=>exp (∑i,g i (w i))
  let Z:=∫w,W w ∂sample ν n
  have ew(w:Vec n): (W w/Z) • phase (∑i,u i*f i (w i))=
    (∏i,levyWave (g i) (f i) (u i) (w i))/(Z:ℂ):=by
    rw [Complex.real_smul,Complex.ofReal_div]
    have eq:(W w:ℂ)*phase (∑i,u i*f i (w i))=∏i,levyWave (g i) (f i) (u i) (w i):=by
      simp only [W,levyWave,phase,Finset.prod_mul_distrib,Real.exp_sum,Complex.ofReal_prod,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
    rw [←eq];ring
  change (∫w,(W w/Z) • phase (∑i,u i*f i (w i)) ∂sample ν n)=_
  simp_rw [ew];rw [integral_div]
  let ms:∀_:Fin n,MeasureSpace ℝ:=fun _=>⟨(ν:Measure ℝ)⟩
  have A:=@integral_fintype_prod_eq_prod ℂ _ (Fin n) _ (fun _=>ℝ) (fun i=>levyWave (g i) (f i) (u i))
    ms (fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ)))
  have C:=@integral_fintype_prod_eq_prod ℝ _ (Fin n) _ (fun _=>ℝ) (fun i w=>exp (g i w))
    ms (fun _=>inferInstanceAs (SigmaFinite (ν:Measure ℝ)))
  have z:Z=∏i,∫w,exp (g i w) ∂(ν:Measure ℝ):=by dsimp only [Z,W];simp_rw [Real.exp_sum];exact C
  change (∫w,∏i,levyWave (g i) (f i) (u i) (w i) ∂sample ν n)/(Z:ℂ)=_
  change (∫w,∏i,levyWave (g i) (f i) (u i) (w i) ∂sample ν n)=_ at A
  rw [A,z,Complex.ofReal_prod,←Finset.prod_div_distrib];rfl

end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

def levyLinear (β d w:ℝ):ℝ:=w-β*d*w^2/2

theorem levy_differences {t β B d:ℝ} (t1:1≤t) (B1:1≤B) (bc:|β|≤2*t) (small:levyScale t B d≤1/8):
    ∀x y,|x|≤B→|y|≤B→ |x-y|≤2*|levyLinear β d x-levyLinear β d y| ∧
      ∀u,|u|≤t→|(u*d)*(levyLinear β d x-levyLinear β d y)|≤π:=by
  intro x y hx hy
  have bn:0≤B:=zero_le_one.trans B1
  have tn:0≤t:=zero_le_one.trans t1
  have br:B≤(1+B)^2:=by nlinarith only [bn,sq_nonneg B]
  have td:t*|d| *B≤1/8:=(mul_le_mul_of_nonneg_left br (mul_nonneg tn (abs_nonneg _))).trans small
  have sa:|x+y|≤2*B:=(abs_add_le ..).trans (by linarith only [hx,hy])
  have qb:|β*d*(x+y)/2|≤1/2:=by
    rw [abs_div,abs_of_pos (by norm_num:0<(2:ℝ)),abs_mul,abs_mul]
    have h:=mul_le_mul (mul_le_mul_of_nonneg_right bc (abs_nonneg d)) sa (abs_nonneg _) (by positivity)
    nlinarith only [td,h]
  have f:levyLinear β d x-levyLinear β d y=(x-y)*(1-β*d*(x+y)/2):=by unfold levyLinear;ring
  have lo:1/2≤1-β*d*(x+y)/2:=by linarith only [(le_abs_self _).trans qb]
  have hi:1-β*d*(x+y)/2≤2:=by linarith only [(abs_le.mp qb).1]
  rw [f,abs_mul,abs_of_nonneg (show 0≤1-β*d*(x+y)/2 by linarith only [lo])]
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left lo (abs_nonneg (x-y))]
  · intro u hu
    have ab:=abs_sub x y
    have cap:=mul_le_mul (mul_le_mul_of_nonneg_right hu (abs_nonneg d))
      (mul_le_mul (by linarith only [ab,hx,hy]:|x-y|≤2*B) hi (by linarith only [lo]) (by positivity))
      (mul_nonneg (abs_nonneg _) (by linarith only [lo])) (mul_nonneg tn (abs_nonneg _))
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (show 0≤1-β*d*(x+y)/2 by linarith only [lo])]
    linarith only [Real.two_le_pi,show (t*|d|)*(2*B*2)=4*(t*|d| *B) by ring,td,cap]

theorem levy_interval {n:ℕ} (ν:ProbabilityMeasure ℝ) {B t β γ:ℝ} (weights:weightClass ν B)
    (B1:1≤B) (t1:1≤t) (βcap:|β|≤2*t) (γcap:|γ|≤t) (d:Vec n) (small:∀i,levyScale t B (d i)≤1/8)
    (unit:(∑i,(d i)^2)=1) (z h:ℝ) (hn:0≤h):
    ((sample ν n).tilted (fun w=>∑i,levyRow B β γ (d i) (w i))).real
      {w | |((∑i,(d i*w i-β*(d i*w i)^2/2))-z)|≤h}≤4*sqrt (π/levyDecay)*(h+2/t):=by
  let f:=fun i=>levyLinear β (d i)
  let g:=fun i=>levyRow B β γ (d i)
  let Y:=fun w:Vec n=>∑i,(d i*w i-β*(d i*w i)^2/2)
  let μ:=(sample ν n).tilted (fun w=>∑i,g i (w i))
  have fm(i:Fin n):Measurable (f i):=by change Measurable (fun w=>w-β*d i*w^2/2);fun_prop
  have gm(i:Fin n):Measurable (g i):=by change Measurable (fun w=>levyRow B β γ (d i) w);unfold levyRow;have cm:=cut_measurable B;fun_prop
  have cap(i:Fin n)(w:ℝ):|g i w|≤1:=(levy_row_bounds B1 t1 βcap γcap (small i) w).1
  have ym:Measurable Y:=by dsimp [Y];fun_prop
  have ei:Integrable (fun w:Vec n=>exp (∑i,g i (w i))) (sample ν n):=by
    apply int_bdd (sample ν n) (Finset.measurable_sum _ fun i _=>(gm i).comp (measurable_pi_apply i)).exp
    intro w;rw [abs_of_pos (exp_pos _)];apply exp_le_exp.mpr
    exact (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum (s:=univ) (fun i _=>cap i (w i))))
  haveI : IsProbabilityMeasure μ:=isProbabilityMeasure_tilted ei
  have dc:0<levyDecay:=by dsimp only [levyDecay]; positivity
  apply small_ball_from_cosine_band μ Y ym (lt_of_lt_of_le zero_lt_one t1) dc _ z h hn
  intro b u hu
  have bound(i:Fin n):‖levyFourier ν (g i) (f i) (u*d i)‖≤exp (-levyDecay*(u*d i)^2):=by
    have b:=levy_differences t1 B1 βcap (small i)
    exact nonlinear_fourier_bound ν weights (f i) (g i) (fm i) (gm i) (cap i)
      (fun x y hx hy=>(b x y hx hy).2 u hu) (fun x y hx hy=>(b x y hx hy).1)
  have arg(w:Vec n):u*(Y w-b)= -(u*b)+(∑i,u*d i*f i (w i)):=by
    dsimp only [Y,f,levyLinear];rw [mul_sub,Finset.mul_sum,sub_eq_neg_add];congr 1
    apply Finset.sum_congr rfl;intro i _;ring
  have ei':Integrable (fun w=>phase (u*(Y w-b))) μ:=by
    apply (integrable_const (1:ℝ)).mono' (show Measurable (fun w=>phase (u*(Y w-b))) by dsimp only [phase];fun_prop).aestronglyMeasurable
    exact ae_of_all _ fun w=>(Complex.norm_exp_ofReal_mul_I _).le
  have ph(w):phase (u*(Y w-b))=phase (-(u*b))*phase (∑i,u*d i*f i (w i)):=by
    rw [arg];dsimp only [phase];rw [Complex.ofReal_add,add_mul,Complex.exp_add]
  have re:(∫w,cos (u*(Y w-b)) ∂μ)=(∫w,phase (u*(Y w-b)) ∂μ).re:=by
    simpa only [phase,RCLike.re_to_complex,Complex.exp_ofReal_mul_I_re] using (integral_re ei').symm.symm
  rw [re];apply (Complex.re_le_norm _).trans
  simp_rw [ph];rw [integral_const_mul,norm_mul,show ‖phase (-(u*b))‖=1 from Complex.norm_exp_ofReal_mul_I _,one_mul]
  change ‖∫w,phase (∑i,(u*d i)*f i (w i)) ∂(sample ν n).tilted (fun w=>∑i,g i (w i))‖≤_
  rw [tilted_array_phase ν g f (fun i=>u*d i),norm_prod]
  apply (Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun i _=>bound i)).trans_eq
  rw [←Real.exp_sum];congr 1
  simp_rw [mul_pow];rw [←Finset.mul_sum];rw [←Finset.mul_sum,unit,mul_one]
end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

def millsIntervalPrice (B:ℝ):ℝ:=4*sqrt (π/levyDecay)*(B+2)
def millsLead (B:ℝ):ℝ:=2+2*geomConstant^2*exp 2*millsIntervalPrice B

/-- Upper Mills bound for a normalized, bounded-leverage array under the
original iid multiplier law, including self-normalization and atoms. -/
theorem actual_design_upper_mills {n:ℕ} (ν:ProbabilityMeasure ℝ) {B t:ℝ}
    (weights:weightClass ν B) (bt:1≤B) (t1:1≤t) (d:Vec n)
    (unit:(∑i,(d i)^2)=1) (small:∀i,levyScale t B (d i)≤1/8):
    (sample ν n).real {w|t≤partialSN univ (fun i=>w i*d i)}≤
      millsLead B*exp (-(t^2)/2)/t*
        exp (levyTaylor*t^3*(1+B)^6*(∑i,|d i|^3)):=by
  let μ:=sample ν n
  let Q:=boundedScatter B d
  let S:=fun w:Vec n=>∑i,d i*cut B (w i)
  let Z:=exp (levyTaylor*t^3*(1+B)^6*(∑i,|d i|^3))
  let H:=millsIntervalPrice B/t
  have tp:0<t:=lt_of_lt_of_le zero_lt_one t1
  have bn:0≤B:=zero_le_one.trans bt
  have zm:1≤Z:=Real.one_le_exp_iff.mpr (by dsimp only [levyTaylor];positivity)
  have hn:0≤H:=by dsimp [H,millsIntervalPrice];positivity
  have cm(i:Fin n):Measurable (fun w:Vec n=>cut B (w i)):=(cut_measurable _).comp (measurable_pi_apply i)
  have qm:Measurable Q:=Finset.measurable_sum _ fun i _=>(measurable_const.mul (cm i)).pow_const 2
  have sm:Measurable S:=Finset.measurable_sum _ fun i _=>measurable_const.mul (cm i)
  have supp:∀ᵐ w ∂μ,∀ i,cut B (w i)=w i:=by
    apply ae_all_iff.mpr;intro i
    exact (sample_row_preserving ν i).quasiMeasurePreserving.ae (weights.2.2.mono (fun w hw=>show cut B w=w from if_pos hw))
  have maxQ(w:Vec n):Q w≤B^2:=by
    have e:=Finset.sum_le_sum (s:=univ) (fun i _=>mul_le_mul_of_nonneg_left
      (show (cut B (w i))^2≤B^2 by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_cut_cap bn _) 2) (sq_nonneg (d i)))
    simpa only [Q,boundedScatter,mul_pow,←Finset.sum_mul,unit,one_mul] using e
  have tilts(β γ:ℝ)(bp:0<β)(bu:β≤2*t)(bl:t/B≤β)(gu:|γ|≤t):
      let g:=scatterLogTilt S Q β γ
      Integrable (fun x=>exp (g x)) μ ∧ (∫x,exp (g x) ∂μ)≤Z ∧
      ∀z,(μ.tilted g).real {x | |(S x-β*Q x/2)-z|≤1/β}≤H:=by
    intro g
    let l:=fun w:Vec n=>∑i,levyRow B β γ (d i) (w i)
    have eu:|β|≤2*t:=by rwa [abs_of_pos bp]
    have id:g=l:=by
      funext w
      change β*((∑i,d i*cut B (w i))-β*(∑i,(d i*cut B (w i))^2)/2)+γ*((∑i,(d i*cut B (w i))^2)-1)=_
      let x:=fun i=>d i*cut B (w i)
      have row(i):levyRow B β γ (d i) (w i)= β*x i-(β^2/2)*(x i)^2+γ*((x i)^2-(d i)^2):=by dsimp [x,levyRow];ring
      change β*((∑i,x i)-β*(∑i,(x i)^2)/2)+γ*((∑i,(x i)^2)-1)=∑i,levyRow B β γ (d i) (w i)
      simp only [row,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,unit];ring
    rw [id]
    have lm:Measurable l:=by
      apply Finset.measurable_sum;intro i _
      exact ((measurable_const.mul (cm i)).sub (((measurable_const.mul (cm i)).pow_const 2).div_const _)).add
        (measurable_const.mul (((cm i).pow_const 2).sub_const _))
    have li:Integrable (fun w=>exp (l w)) μ:=by
      apply int_bdd _ lm.exp (V:=exp (n:ℝ));intro w;rw [abs_of_pos (exp_pos _)];apply exp_le_exp.mpr
      simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] using
        (Finset.sum_le_sum (s:=univ) (fun i _=>(le_abs_self _).trans ((levy_row_bounds bt t1 eu gu (small i) (w i)).1)))
    refine ⟨li,levy_moment ν weights bt t1 eu gu d small,?_⟩;intro z
    have a:=levy_interval ν weights bt t1 eu gu d small unit z (1/β) (one_div_nonneg.mpr bp.le)
    have b: 1/β≤B/t:=by
      apply (div_le_div_iff₀ bp tp).mpr
      have h:=(div_le_iff₀ (lt_of_lt_of_le zero_lt_one bt)).mp bl
      linarith only [h]
    have hs:∀ᵐ w ∂(μ.tilted l),∀i,cut B (w i)=w i:=(tilted_absolutelyContinuous μ l).ae_le supp
    have sets:{w | |(S w-β*Q w/2)-z|≤1/β}=ᵐ[μ.tilted l]{w:Vec n| |(∑i,(d i*w i-β*(d i*w i)^2/2))-z|≤1/β}:=by
      filter_upwards [hs] with w hw;dsimp only [Set.mem_setOf_eq,S,Q,boundedScatter];change (|_-z|≤1/β) = (|_-z|≤1/β)
      simp only [hw,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.mul_sum]
    rw [measureReal_congr sets]
    refine a.trans ((mul_le_mul_of_nonneg_left (add_le_add_right b _) (by positivity : 0≤4*sqrt (π/levyDecay))).trans_eq ?_)
    dsimp only [H,millsIntervalPrice];ring
  have big:=scatter_upper_tail μ S Q sm qm bt tp (exp_nonneg _) hn tilts
  have little:=weighted_low_scatter ν d weights bt tp unit small
  let E:Set (Vec n):={w|t≤partialSN univ (fun i=>w i*d i)}
  let A:Set (Vec n):={w|Q w≤1/2}
  let F:Set (Vec n):={w|1/2≤Q w ∧ Q w≤B^2 ∧ t*sqrt (Q w)≤S w}
  have sub:∀ᵐ w ∂μ, w∈E → w∈A∪F:=by
    filter_upwards [supp] with w hw;intro hit
    by_cases q:Q w≤1/2
    · exact Or.inl q
    · refine Or.inr ⟨(le_of_not_ge q),maxQ w,?_⟩
      have pos:0<Q w:=lt_trans (by norm_num) (lt_of_not_ge q)
      have id:partialSN univ (fun i=>w i*d i)=S w/sqrt (Q w):=by
        simp only [partialSN,S,Q,boundedScatter,hw,mul_comm]
      change t≤_ at hit;rw [id] at hit;exact (le_div_iff₀ (sqrt_pos.mpr pos)).mp hit
  have mr:μ.real E≤μ.real (A∪F):=ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
  have tail:= mr.trans ((measureReal_union_le _ _).trans (add_le_add little big))
  have mills:exp (-(t^2))≤2*exp (-(t^2)/2)/t:=by
    apply (le_div_iff₀ tp).mpr
    have g:t≤2*exp (t^2/2):=by nlinarith only [Real.add_one_le_exp (t^2/2),sq_nonneg (t-1/2)]
    have h:=mul_le_mul_of_nonneg_left g (exp_nonneg (-(t^2)))
    calc exp (-(t^2))*t≤_:=h
         _ = _:=by rw [mul_left_comm,←Real.exp_add];congr 2;ring
  refine tail.trans ?_
  have m:exp (-(t^2))≤(2*exp (-(t^2)/2)/t)*Z:=mills.trans (le_mul_of_one_le_right (by positivity) zm)
  apply (add_le_add_right m _).trans_eq
  dsimp only [H,millsLead,Z];ring
end OrdinaryWildThreeHalves
end


section
open Real MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal NNReal
namespace OrdinaryWildThreeHalves

/-- An unconditional two-sided moderate-deviation bound for capped ordinary
wild weights, with constants uniform in the fixed coefficient design. -/
theorem bounded_design_mills_ordinary {B:ℝ} (bt:1≤B):
    ∃δ C:ℝ, 0<δ ∧ 0≤C ∧ ∀ν:ProbabilityMeasure ℝ,weightClass ν B → BoundedDesignMills ν δ C:=by
  let δ:=1/(8*(1+B)^2)
  let K:=levyTaylor*(1+B)^6
  let V:=millsLead B
  let C:=max (2*exp 1) (max (4*V) K)
  have bn:0≤B:=zero_le_one.trans bt
  have kn:0≤K:=by dsimp [K,levyTaylor];positivity
  have vn:0≤V:=by dsimp [V,millsLead,millsIntervalPrice];positivity
  have kc:K≤C:=(le_max_right ..).trans (le_max_right ..)
  have vc:4*V≤C:=(le_max_left ..).trans (le_max_right ..)
  have ec:2*exp 1≤C:=le_max_left ..
  have cn:0≤C:=kn.trans kc
  refine ⟨δ,C,by dsimp [δ];positivity,cn,?_⟩
  intro ν wt n d s sp unit small
  let U:=∑i,|d i|^3
  have un:0≤U:=by dsimp [U];positivity
  have ds:0<1+s:=by linarith
  let H:=exp (-(s^2)/2)
  have hp:0≤H:=exp_nonneg _
  by_cases hs:1≤s
  · have lead:∀i,levyScale s B (d i)≤1/8:=by
      intro i
      have h: s*|d i|≤δ:=(mul_le_mul_of_nonneg_right (show s≤1+s by linarith) (abs_nonneg _)).trans (small i)
      have h':=(le_div_iff₀ (by positivity : 0<8*(1+B)^2)).mp h
      dsimp only [levyScale];linarith only [h']
    have upper:=actual_design_upper_mills ν wt bt hs d unit lead
    have negunit:(∑i,(-d i)^2)=1:=by simpa only [neg_sq] using unit
    have negsmall:∀i,levyScale s B (-d i)≤1/8:=by simpa only [levyScale,abs_neg] using lead
    have lower:=actual_design_upper_mills ν wt bt hs (fun i=> -d i) negunit negsmall
    simp only [abs_neg] at lower
    let T:=fun w:Vec n=>partialSN univ (fun i=>w i*d i)
    have inv(w:Vec n):partialSN univ (fun i=>w i*(-d i))= -T w:=by
      simp only [T,partialSN,mul_neg,neg_sq,Finset.sum_neg_distrib,neg_div]
    have incl:{w | s^2≤(T w)^2} ⊆ {w|s≤T w}∪{w|s≤partialSN univ (fun i=>w i*(-d i))}:=by
      intro w hw;change s^2≤(T w)^2 at hw
      by_cases g:s≤T w
      · exact Or.inl g
      · apply Or.inr;rw [Set.mem_setOf_eq,inv]
        by_contra h
        have h₁:0<s-T w:=sub_pos.mpr (lt_of_not_ge g)
        have h₂:0<s+T w:=by linarith only [lt_of_not_ge h]
        nlinarith only [mul_pos h₁ h₂,hw]
    have tail:=((measureReal_mono (μ:=sample ν n) incl).trans (measureReal_union_le _ _)).trans (add_le_add upper lower)
    have factor:2*(V*H/s)≤C*H/(1+s):=by
      have den:2*V*(1+s)≤C*s:=by
        calc 2*V*(1+s)≤2*V*(2*s):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
             _ = 4*V*s:=by ring
             _ ≤ C*s:=mul_le_mul_of_nonneg_right vc sp.le
      rw [mul_div_assoc'];apply (div_le_div_iff₀ sp ds).mpr
      convert mul_le_mul_of_nonneg_right den hp using 1 <;> ring
    have power:exp (levyTaylor*s^3*(1+B)^6*U)≤exp (C*(1+s)^3*U):=by
      apply exp_le_exp.mpr
      have g:=mul_le_mul kc (pow_le_pow_left₀ sp.le (show s≤1+s by linarith) 3) (by positivity) cn
      convert mul_le_mul_of_nonneg_right g un using 1;dsimp only [K];ring
    refine tail.trans ?_
    change (V*H/s* _)+(V*H/s*_)≤_
    rw [←two_mul,←mul_assoc]
    exact mul_le_mul factor power (exp_nonneg _) (by positivity)
  · have s1:s<1:=lt_of_not_ge hs
    have hmin:exp (-1)≤H:=exp_le_exp.mpr (by nlinarith only [mul_nonneg (sub_nonneg.mpr s1.le) (add_nonneg zero_le_one sp.le)])
    have scale:1≤C*H/(1+s):=by
      apply (le_div_iff₀ ds).mpr
      have g:=mul_le_mul ec hmin (exp_nonneg _) cn
      have id:2*exp 1*exp (-1)=2:=by rw [mul_assoc,←Real.exp_add];norm_num
      linarith only [id,g,s1]
    exact measureReal_le_one.trans (scale.trans (le_mul_of_one_le_right (by positivity) (one_le_exp_iff.mpr (by positivity))))
end OrdinaryWildThreeHalves
end
end
