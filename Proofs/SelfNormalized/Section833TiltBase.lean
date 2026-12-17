import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Probability.Variance
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/- Exact excerpts of the Section 4.1 tools from OrdinaryWildThreeHalves.lean
   (655–660, 2892–2934, 12210–12220, 12527–12539, 13347–13401, 13410–13482).
   Kept in a separate namespace so both builds can be imported together. -/
open MeasureTheory ProbabilityTheory Real Finset Set Filter
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace OrdinaryWildThreeHalves.Calibration.Base
set_option maxHeartbeats 1600000
def sample {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (n : ℕ) :
    Measure (Fin n → α) := Measure.pi fun _ : Fin n => (P : Measure α)

instance {α : Type*} [MeasurableSpace α] (P : ProbabilityMeasure α) (n : ℕ) :
    IsProbabilityMeasure (sample P n) := inferInstanceAs (IsProbabilityMeasure (Measure.pi _))

theorem int_bdd {α:Type*} [MeasurableSpace α] (μ:Measure α) [IsFiniteMeasure μ]
    {f:α→ℝ} (fm:Measurable f) {V:ℝ} (fb:∀x,|f x|≤V) : Integrable f μ :=
  (integrable_const V).mono' fm.aestronglyMeasurable (ae_of_all _ fb)

private theorem tilt_int {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {g:α→ℝ} {L:ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) :
    Integrable (fun x=>exp (g x)) (P:Measure α) :=
  int_bdd _ gm.exp (fun x=>by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))

def rowTilt {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) {L:ℝ}
    (g:α→ℝ) (gm:Measurable g) (cap:∀x,|g x|≤L) : ProbabilityMeasure α :=
  ⟨(P:Measure α).tilted g, isProbabilityMeasure_tilted (tilt_int P gm cap)⟩

private theorem tilt_den_lower {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {g:α→ℝ} {L:ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) :
    exp (-L) ≤ ∫x,exp (g x) ∂(P:Measure α) := by
  simpa using integral_mono (integrable_const (μ:=(P:Measure α)) (exp (-L))) (tilt_int P gm cap)
    (fun x=>exp_le_exp.mpr (abs_le.mp (cap x)).1)

theorem tilted_expectation_bound {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    {g:α→ℝ} {L:ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) {f:α→ℝ}
    (fi:Integrable f (P:Measure α)) (fn:∀x,0≤f x) :
    (∫x,f x ∂(rowTilt P g gm cap : Measure α)) ≤ exp (2*L)*(∫x,f x ∂(P:Measure α)) := by
  change (∫x,f x ∂(P:Measure α).tilted g) ≤ _
  rw [integral_tilted,←integral_const_mul]
  let Z:=∫x,exp (g x) ∂(P:Measure α)
  have dz:=tilt_den_lower P gm cap
  have zp:0<Z:=(exp_pos _).trans_le dz
  have rho(x):exp (g x)/Z≤exp (2*L):=by
    apply (div_le_iff₀ zp).mpr
    calc exp (g x) ≤ exp L:=exp_le_exp.mpr ((le_abs_self _).trans (cap x))
         _ = exp (2*L)*exp (-L):=by rw [←exp_add];congr 1;ring
         _ ≤ _ := mul_le_mul_of_nonneg_left dz (exp_nonneg _)
  let density:=fun x=> exp (g x)/Z
  have fd: Integrable (fun x=> density x*f x) (P:Measure α) := by
    apply (fi.const_mul (exp (2*L))).mono'
      (((gm.exp.div_const _).aestronglyMeasurable).mul fi.aestronglyMeasurable)
    filter_upwards with x
    change ‖exp (g x)/Z * f x‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (div_nonneg (exp_nonneg _) zp.le) (fn x))]
    exact mul_le_mul_of_nonneg_right (rho x) (fn x)
  apply integral_mono fd (fi.const_mul _)
  exact fun x=>mul_le_mul_of_nonneg_right (rho x) (fn x)
theorem sample_row_preserving {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α) {n:ℕ} (i:Fin n):
    MeasurePreserving (fun x:Fin n→α=>x i) (sample Q n) (Q:Measure α):=by
  classical
  refine ⟨measurable_pi_apply _,?_⟩
  ext S hS;rw [Measure.map_apply (measurable_pi_apply _) hS]
  change (Measure.pi fun _:Fin n=>(Q:Measure α)) ((Function.eval i) ⁻¹' S)=_
  rw [←univ_pi_update_univ,Measure.pi_pi]
  have id(j:Fin n):(Q:Measure α) (Function.update (fun _:Fin n=>Set.univ) i S j)=
      if j=i then (Q:Measure α) S else 1:=by by_cases h:j=i <;> simp [Function.update,h]
  simp only [id,Finset.prod_ite_eq',Finset.mem_univ,if_true]

theorem integrable_row_tilt {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α) {L:ℝ}
    {g f:α→ℝ} (gm:Measurable g) (cap:∀x,|g x|≤L) (fi:Integrable f (P:Measure α)):
    Integrable f (rowTilt P g gm cap:Measure α):=by
  have eg:Integrable (fun x=>exp (g x)) (P:Measure α):=(integrable_const (exp L)).mono'
    gm.exp.aestronglyMeasurable (ae_of_all _ fun x=>by
      rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap _)))
  change Integrable f ((P:Measure α).tilted g)
  rw [integrable_tilted_iff eg f]
  refine (fi.abs.const_mul (exp L)).mono' ((gm.exp.aestronglyMeasurable.smul fi.aestronglyMeasurable)) ?_
  filter_upwards with x
  rw [smul_eq_mul,Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self _).trans (cap _))) (abs_nonneg _)

/-- Second-moment identity for a partial average normalized by the *full*
sample size. The row law and the subset of observations are arbitrary. -/
theorem iid_block_fluctuation_sq {α:Type*} [MeasurableSpace α] (Q:ProbabilityMeasure α)
    {n:ℕ} [NeZero n] (I:Finset (Fin n)) (f:α→ℝ) (fm:Measurable f)
    (h2:Integrable (fun y=>f y^2) (Q:Measure α)):
    let m:=∫y,f y ∂(Q:Measure α)
    let v:=fun x:Fin n→α=>(∑i∈I,(f (x i)-m))/(n:ℝ)
    Integrable (fun x=>(v x)^2) (sample Q n) ∧
      (∫x,(v x)^2 ∂sample Q n)≤I.card*(∫y,f y^2 ∂(Q:Measure α))/(n:ℝ)^2:=by
  intro m v
  let μ:=sample Q n
  let g:=fun (i:Fin n)(x:Fin n→α)=>f (x i)
  have gm(i:Fin n):Measurable (g i):=fm.comp (measurable_pi_apply _)
  have push(i:Fin n):=sample_row_preserving (n:=n) Q i
  have single (w:α→ℝ) (wm:Measurable w) (i:Fin n):
      (∫x:Fin n→α,w (x i) ∂μ)=∫y,w y ∂(Q:Measure α):=by
    have z:=integral_map (μ:=μ) (show AEMeasurable (fun x:Fin n→α=>x i) μ from (measurable_pi_apply _).aemeasurable)
      (show AEStronglyMeasurable w _ from wm.aestronglyMeasurable)
    rw [(push i).map_eq] at z
    exact z.symm
  have g2(i:Fin n):MemLp (g i) 2 μ:=
    (memLp_two_iff_integrable_sq (gm i).aestronglyMeasurable).mpr
       ((push i).integrable_comp (fm.pow_const 2).aestronglyMeasurable |>.mpr h2)
  have ind0:iIndepFun (fun (i:Fin n) (x:Fin n→α)=>x i) μ:=by
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i=> (measurable_pi_apply i).aemeasurable)).mpr
    change μ.map id=_
    rw [Measure.map_id]
    change Measure.pi (fun _:Fin n=>(Q:Measure α))=_
    apply congrArg Measure.pi
    funext i
    exact (push i).map_eq.symm
  have ind:iIndepFun g μ:=ind0.comp (fun _=>f) (fun _=>fm)
  have one(i:Fin n):variance (g i) μ≤∫y,f y^2 ∂(Q:Measure α):=by
    rw [variance_def' (g2 i)]
    change (∫x:Fin n→α,(f (x i))^2 ∂μ)-(∫x:Fin n→α,f (x i) ∂μ)^2≤_
    rw [single (fun y=>f y^2) (fm.pow_const _) i]
    linarith only [sq_nonneg (∫x:Fin n→α,f (x i) ∂μ)]
  let S: (Fin n→α)→ℝ:=∑i∈I,g i
  have s2:MemLp S 2 μ:=memLp_finset_sum' _ fun i _=>g2 i
  have smean:(∫x,S x ∂μ)=(I.card:ℝ)*m:=by
    simp only [S,Finset.sum_apply]
    rw [integral_finset_sum I (fun i _=>(g2 i).integrable one_le_two)]
    simp only [g,single f fm,Finset.sum_const,nsmul_eq_mul,m]
  have rows(x:Fin n→α):v x=(S x-(∫w,S w ∂μ))/n:=by
    dsimp only [v,S]
    rw [smean];simp only [Finset.sum_apply,g,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  have vsum:variance S μ=∑i∈I,variance (g i) μ:=
    IndepFun.variance_sum (fun i _=>g2 i) (fun i _ j _ hj=>ind.indepFun hj)
  have gs:Integrable (fun x=>(S x-(∫y,S y ∂μ))^2) μ:= (s2.sub (memLp_const _)).integrable_sq
  constructor
  · simp_rw [rows,div_pow];exact gs.div_const _
  · simp_rw [rows,div_pow]
    rw [integral_div,←variance_eq_integral s2.aestronglyMeasurable.aemeasurable,vsum]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact (Finset.sum_le_sum fun i _=>one i).trans_eq (by rw [Finset.sum_const,nsmul_eq_mul])
private theorem finite_second_exp_tilt_change (x L:ℝ) (cap:|x|≤L) :
    |exp x-1| ≤ exp L*|x| := by
  have L0:0≤L:=(abs_nonneg _).trans cap
  have e1:=one_le_exp L0
  by_cases xp:0≤x
  · have lower:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (exp_nonneg x)
    rw [←Real.exp_add,neg_add_cancel,Real.exp_zero] at lower
    rw [abs_of_nonneg (sub_nonneg.mpr (one_le_exp xp)),abs_of_nonneg xp]
    have up:=mul_le_mul_of_nonneg_right (exp_le_exp.mpr ((le_abs_self x).trans cap)) xp
    nlinarith only [lower,up]
  · have xn:=le_of_not_ge xp
    rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_one_iff.mpr xn)),abs_of_nonpos xn]
    nlinarith only [Real.add_one_le_exp x,mul_le_mul_of_nonneg_right e1 (neg_nonneg.mpr xn)]

/-- Tilt drift for a centered square-integrable feature f. The coefficient of |a| uses
only the two second moments. The linear tilt can involve a different coordinate. -/
theorem finite_second_tilt_drift {α:Type*} [MeasurableSpace α] (P:ProbabilityMeasure α)
    (f v:α→ℝ) (fm:Measurable f) (vm:Measurable v) {a L:ℝ}
    (f₂:Integrable (fun x=>f x^2) (P:Measure α)) (v₂:Integrable (fun x=>v x^2) (P:Measure α)) (cap:∀x,|a*v x|≤L)
    (zero:(∫x,f x ∂(P:Measure α))=0) :
    let g:=fun x=>a*v x
    let Q:=rowTilt P g (measurable_const.mul vm) cap
    |∫x,f x ∂(Q:Measure α)| ≤ exp (2*L)*|a| *
      (((∫x,(f x)^2 ∂(P:Measure α))+(∫x,(v x)^2 ∂(P:Measure α)))/2) := by
  intro g Q
  let μ:Measure α:=P
  let Z:=∫x,exp (g x) ∂μ
  have gm:Measurable g:=measurable_const.mul vm
  have ii {w:α→ℝ} (wm:Measurable w) {b:ℝ} (cw:∀x,|w x|≤b):Integrable w μ:=
    (integrable_const b).mono' wm.aestronglyMeasurable (ae_of_all _ cw)
  have fi:=((memLp_two_iff_integrable_sq fm.aestronglyMeasurable).mpr f₂).integrable one_le_two
  have denI:Integrable (fun x=>exp (g x)) μ:=ii gm.exp
    (fun x=>by rw [abs_of_pos (exp_pos _)];exact exp_le_exp.mpr ((le_abs_self _).trans (cap x)))
  have dz:exp (-L)≤Z:=by
    simpa [Z] using integral_mono (integrable_const (μ:=μ) (exp (-L))) denI
      (fun x=>exp_le_exp.mpr (abs_le.mp (cap x)).1)
  have zp:0<Z:=(exp_pos _).trans_le dz
  let C:=exp L*|a|/2
  let D:=fun x=> (exp (g x)-1)*f x
  have bound(x):‖D x‖≤C*(f x^2+v x^2):=by
    change |(exp (g x)-1)*f x|≤_
    rw [abs_mul]
    have e:=finite_second_exp_tilt_change (g x) L (cap x)
    rw [show |g x|=|a| * |v x| by exact abs_mul ..] at e
    have tri:=mul_le_mul_of_nonneg_right e (abs_nonneg (f x))
    have h : 2*|v x| *|f x|≤f x^2+v x^2 := by nlinarith only [sq_nonneg (|v x|-|f x|),sq_abs (v x),sq_abs (f x)]
    dsimp only [C]
    nlinarith only [tri,mul_le_mul_of_nonneg_left h (mul_nonneg (exp_nonneg L) (abs_nonneg a))]
  have major:Integrable (fun x=>C*(f x^2+v x^2)) μ:=(f₂.add v₂).const_mul _
  have di:=major.mono' (((gm.exp.sub measurable_const).mul fm).aestronglyMeasurable) (ae_of_all _ bound)
  have est:=norm_integral_le_of_norm_le (f:=D) major (ae_of_all _ bound)
  rw [Real.norm_eq_abs,integral_const_mul,integral_add f₂ v₂] at est
  have exactTilt: (∫x,f x ∂(Q:Measure α)) = (∫x,D x ∂μ)/Z := by
    change (∫x,f x ∂μ.tilted g)=_
    rw [integral_tilted]
    have pt(x): (exp (g x)/Z) • f x=(D x+f x)/Z:=by dsimp [D];ring
    change (∫x,(exp (g x)/Z) • f x ∂μ)=_
    simp_rw [pt];rw [integral_div,integral_add di fi,zero,add_zero]
  rw [exactTilt,abs_div,abs_of_pos zp]
  apply (div_le_iff₀ zp).mpr
  have ratio:exp L≤exp (2*L)*Z:=by
    rw [show exp L=exp (2*L)*exp (-L) by rw [←Real.exp_add];congr 1;ring]
    exact mul_le_mul_of_nonneg_left dz (exp_nonneg _)
  let b:=(∫x,f x^2 ∂μ)+(∫x,v x^2 ∂μ)
  have b0:0≤b:=add_nonneg (integral_nonneg (fun _=>sq_nonneg _)) (integral_nonneg (fun _=>sq_nonneg _))
  have num:|∫x,D x ∂μ|≤C*b:=est
  change _≤exp (2*L)*|a| *(b/2)*Z
  dsimp only [C] at num
  apply num.trans
  calc exp L*|a|/2*b=exp L*(|a| *b/2):=by ring
       _ ≤ (exp (2*L)*Z)*(|a| *b/2):=mul_le_mul_of_nonneg_right ratio (by positivity)
       _ = _ := by ring


#print axioms finite_second_tilt_drift
#print axioms iid_block_fluctuation_sq
end OrdinaryWildThreeHalves.Calibration.Base
