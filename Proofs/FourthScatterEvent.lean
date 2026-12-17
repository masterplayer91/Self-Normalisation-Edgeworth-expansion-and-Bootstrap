import ScaledMonomialWindow
open MeasureTheory ProbabilityTheory Real Set Finset
open scoped BigOperators Classical
noncomputable section
namespace SelfNormalized.EmpiricalReservoir
open Experiments Specification EmpiricalMoments EmpiricalMarks OrdinaryCLT EmpiricalEndpoint EmpiricalOrdinary
variable {Ω:Type*}[MeasurableSpace Ω]

theorem square_mean_cheb (μ:Measure Ω)[IsProbabilityMeasure μ] (f:Ω→ℝ)(mf:Measurable f){J δ:ℝ}
    (i2:Integrable (fun x=>f x^2) μ)(b2:(∫x,f x^2 ∂μ)≤J)(dp:0<δ)
    (n:ℕ)[NeZero n]:
    (Measure.pi (fun _:Fin n=>μ)).real {x|δ≤|ravg f x-∫y,f y ∂μ|}≤J/(δ^2*n):=by
  let c:=∫x,f x ∂μ;let g:=fun x=>f x-c
  have ml:MemLp f 2 μ:=(memLp_two_iff_integrable_sq mf.aestronglyMeasurable).2 i2
  have mg:MemLp g 2 μ:=ml.sub (memLp_const _)
  have zg:(∫x,g x ∂μ)=0:=by dsimp only [g];rw [integral_sub (ml.integrable (by norm_num)) (integrable_const _),integral_const];simp [c]
  obtain ⟨iM,eq⟩:=iid_mark_mean_square μ n (NeZero.pos n) g (mf.sub_const _) mg zg
  let Q:=Measure.pi (fun _:Fin n=>μ)
  have np:0<(n:ℝ):=by exact_mod_cast NeZero.pos n
  have mgr(x:Fin n→Ω):EmpiricalMarks.meanMark g x=ravg f x-c:=by
    simp only [EmpiricalMarks.meanMark,ravg,g,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];field_simp <;> ring
  have ev:{x:Fin n→Ω|δ≤|ravg f x-c|}⊆{x|δ^2≤EmpiricalMarks.meanMark g x^2}:=by
    intro x hx;change δ^2≤_;rw [mgr];simpa only [sq_abs] using pow_le_pow_left₀ dp.le hx 2
  have mk:=mul_meas_ge_le_integral_of_nonneg (μ:=Q) (f:=fun x=>EmpiricalMarks.meanMark g x^2)
    (ae_of_all _ (fun x=>sq_nonneg _)) iM (δ^2)
  have var:(∫x,g x^2 ∂μ)≤J:=by
    change (∫x,(f x-∫t,f t ∂μ)^2 ∂μ)≤_;rw [←variance_eq_integral mf.aemeasurable]
    exact (variance_le_expectation_sq mf.aestronglyMeasurable).trans b2
  apply (measureReal_mono ev).trans
  rw [eq] at mk
  rw [le_div_iff₀ (mul_pos (sq_pos_of_pos dp) np)]
  have h:δ^2*Q.real {x|δ^2≤EmpiricalMarks.meanMark g x^2}*n≤∫x,g x^2 ∂μ:=(le_div_iff₀ np).mp mk
  linarith only [h,var]

abbrev ScatterIndex (p:ℕ):=Fin p ⊕ (Fin p×Fin p)
def scatterTest {p:ℕ}:ScatterIndex p→Vec p→ℝ
  | Sum.inl i=>fun x=>x i
  | Sum.inr (i,j)=>fun x=>x i*x j

theorem cube_scatter_event {p:ℕ}[NeZero p](P:RowLaw p){M δ:ℝ}(mom:momentBound P 4 M)(dp:0<δ)
    (n:ℕ)[NeZero n]:
    ∃E:Set (Rows n p),(Measure.pi (fun _:Fin n=>(P:Measure (Vec p)))).real E≤
      (Fintype.card (ScatterIndex p):ℝ)*(1+p*M)/(δ^2*n) ∧ ∀x:Rows n p,x∉E →
      ∀j,|ravg (scatterTest j) x-∫z,scatterTest j z ∂(P:Measure (Vec p))|≤δ:=by
  let μ:=(P:Measure (Vec p));haveI:IsProbabilityMeasure μ:=P.2
  obtain ⟨in4,b4⟩:=norm_moment P (by norm_num:0≤(4:ℝ)) mom
  have natp(x:Vec p):‖x‖^(4:ℝ)=‖x‖^(4:ℕ):=Real.rpow_natCast _ 4
  simp_rw [natp] at in4 b4
  let e:=fun j:ScatterIndex p=>{x:Rows n p|δ≤|ravg (scatterTest j) x-∫z,scatterTest j z ∂μ|}
  let Q:=Measure.pi (fun _:Fin n=>μ)
  have mk(j:ScatterIndex p):Q.real (e j)≤(1+p*M)/(δ^2*n):=by
    have meas:Measurable (scatterTest j):=by cases j with
      | inl a=>exact measurable_pi_apply a
      | inr a=>exact (measurable_pi_apply a.1).mul (measurable_pi_apply a.2)
    have bd(x:Vec p):scatterTest j x^2≤1+‖x‖^4:=by
      cases j with
      | inl a=>
        change x a^2≤_;have w:=pow_le_pow_left₀ (abs_nonneg _) (abs_coord x a) 2
        rw [sq_abs] at w;nlinarith only [w,sq_nonneg (‖x‖^2-1),pow_nonneg (norm_nonneg x) 4]
      | inr z=>
        change (x z.1*x z.2)^2≤_
        have w:=mul_le_mul (abs_coord x z.1) (abs_coord x z.2) (abs_nonneg _) (norm_nonneg _)
        rw [←abs_mul,←sq] at w
        have v:=pow_le_pow_left₀ (abs_nonneg _) w 2;rw [sq_abs] at v;nlinarith only [v]
    have ib:Integrable (fun x=>1+‖x‖^4) μ:=(integrable_const _).add in4
    have it:Integrable (fun x=>scatterTest j x^2) μ:=ib.mono' (meas.pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ (fun x=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact bd x))
    apply square_mean_cheb μ _ meas it _ dp
    apply (integral_mono it ib bd).trans
    rw [integral_add (integrable_const _) in4,integral_const,measureReal_univ_eq_one,one_smul]
    linarith only [b4]
  refine ⟨⋃j,e j,(measureReal_iUnion_fintype_le _).trans ?_,?_⟩
  · exact (sum_le_sum (s:=univ) (fun j _=>mk j)).trans_eq (by simp [mul_div_assoc])
  · intro x good j;exact le_of_lt (lt_of_not_ge (fun h=>good (mem_iUnion.mpr ⟨j,h⟩)))
end SelfNormalized.EmpiricalReservoir
#print axioms SelfNormalized.EmpiricalReservoir.cube_scatter_event
