import EmpiricalGaussianCritical
open MeasureTheory ProbabilityTheory Finset Real
open scoped BigOperators
noncomputable section
namespace SelfNormalized.EmpiricalOrdinary
open Experiments Specification

theorem sup_third_le_sum {p:ℕ} [NeZero p] (x:Vec p) :
    ‖x‖^3≤∑i,|x i|^3 := by
  obtain ⟨j,hj,hm⟩:=Finset.exists_max_image Finset.univ (fun i:Fin p=>|x i|) Finset.univ_nonempty
  have norm:‖x‖≤|x j|:=(pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i=>by simpa only [Real.norm_eq_abs] using hm i (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) norm 3).trans (Finset.single_le_sum (f:=fun i=>|x i|^3) (fun i _=>by positivity) hj)

theorem sup_third {p:ℕ}[NeZero p](P:RowLaw p){M:ℝ}(mom:momentBound P 3 M):
    Integrable (fun x:Vec p=>‖x‖^3) (P:Measure _) ∧ (∫x:Vec p,‖x‖^3 ∂(P:Measure _))≤p*M:=by
  have im(i:Fin p):Integrable (fun x:Vec p=>|x i|^3) (P:Measure _):=by
    simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] using (mom i).1
  have b(i:Fin p):(∫x:Vec p,|x i|^3 ∂(P:Measure _))≤M:=by
    simpa only [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast] using (mom i).2
  have is:=integrable_finset_sum Finset.univ (fun i _=>im i)
  have ia:Integrable (fun x:Vec p=>‖x‖^3) (P:Measure _):=by
    apply is.mono' (measurable_id.norm.pow_const (3:ℕ)).aestronglyMeasurable
    filter_upwards with x
    simpa only [id_eq,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg x) 3)] using sup_third_le_sum x
  refine ⟨ia,(integral_mono ia is sup_third_le_sum).trans ?_⟩
  rw [integral_finset_sum _ (fun i _=>im i)]
  simpa using (Finset.sum_le_sum (s:=Finset.univ) (fun i _=>b i))

def mask {p:ℕ}(h:ℝ)(x:Vec p):Vec p:=if h*‖x‖≤1 then x else 0

theorem mask_meas {p:ℕ}(h:ℝ):Measurable (mask (p:=p) h):=by
  unfold mask;apply Measurable.ite (measurableSet_le (measurable_const.mul measurable_id.norm) measurable_const) measurable_id measurable_const

theorem mask_small {p:ℕ}{h:ℝ}(hp:0<h)(x:Vec p):
    ‖mask h x‖≤‖x‖ ∧ h*‖mask h x‖≤1 ∧
    ‖mask h x-x‖≤h^2*‖x‖^3 ∧
    ∀i j,|(mask h x) i*(mask h x) j-x i*x j|≤h*‖x‖^3:=by
  by_cases small:h*‖x‖≤1
  · simp only [mask,if_pos small,sub_self,norm_zero,abs_zero]
    exact ⟨le_rfl,small,by positivity,fun _ _=>by positivity⟩
  · simp only [mask,if_neg small,norm_zero,mul_zero,Pi.zero_apply,zero_mul,zero_sub,norm_neg,abs_neg]
    have e:1≤h*‖x‖:=(lt_of_not_ge small).le
    have e2:1≤(h*‖x‖)^2:=one_le_pow₀ e
    have b(i):|x i|≤‖x‖:=by simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
    refine ⟨norm_nonneg _,by norm_num,?_,?_⟩
    · nlinarith only [mul_le_mul_of_nonneg_right e2 (norm_nonneg x)]
    · intro i j;rw [abs_mul]
      have v:|x i| *|x j|≤‖x‖^2:=by simpa only [pow_two] using mul_le_mul (b i) (b j) (abs_nonneg _) (norm_nonneg _)
      nlinarith only [v,mul_le_mul_of_nonneg_right e (sq_nonneg ‖x‖)]

/-- All three deterministic trimming estimates are linear in the original moment budget,
including bias of cross-scatter when raw rows have nonzero mixed third moments. -/
theorem mask_budget {p:ℕ}[NeZero p](P:RowLaw p){M h:ℝ}(mom:momentBound P 3 M)(hp:0<h):
    let μ:=(P:Measure (Vec p));let J:=(p:ℝ)*M
    (∀i,|∫x,(mask h x) i-x i ∂μ|≤h^2*J) ∧
    (∀i j,|∫x,(mask h x) i*(mask h x) j-x i*x j ∂μ|≤h*J) ∧
    Integrable (fun x=>‖mask h x‖^4) μ ∧ (∫x,‖mask h x‖^4 ∂μ)≤J/h:=by
  intro μ J
  obtain ⟨im,mb⟩:=sup_third P mom
  have wmeas:=mask_meas (p:=p) h
  have first(i)(x:Vec p):|(mask h x) i-x i|≤h^2*‖x‖^3:=
    (show |(mask h x-x) i|≤‖mask h x-x‖ from by simpa [Real.norm_eq_abs] using norm_le_pi_norm (mask h x-x) i).trans (mask_small hp x).2.2.1
  have second(i j)(x:Vec p):|(mask h x) i*(mask h x) j-x i*x j|≤h*‖x‖^3:=(mask_small hp x).2.2.2 i j
  have apply_bound(g:Vec p→ℝ)(a:ℝ)(ap:0≤a)(m:Measurable g)(bd:∀x,|g x|≤a*‖x‖^3): |∫x,g x ∂μ|≤a*J:=by
    have bdx(x):‖g x‖≤a*‖x‖^3:=by simpa only [Real.norm_eq_abs] using bd x
    have ig:Integrable g μ:=(im.const_mul a).mono' m.aestronglyMeasurable (ae_of_all _ bdx)
    have v:=norm_integral_le_integral_norm (μ:=μ) g
    rw [Real.norm_eq_abs] at v
    have t:=v.trans (integral_mono ig.norm (im.const_mul a) bdx)
    rw [integral_const_mul] at t
    exact t.trans (mul_le_mul_of_nonneg_left mb ap)
  refine ⟨fun i=>apply_bound _ _ (sq_nonneg _) (((measurable_pi_apply i).comp wmeas).sub (measurable_pi_apply _)) (first i),
    fun i j=>apply_bound _ _ hp.le (by fun_prop) (second i j),?_⟩
  have fourth (x:Vec p):‖mask h x‖^4≤h⁻¹*‖x‖^3:=by
    have m:=mask_small hp x
    have a:‖mask h x‖≤h⁻¹:=by rw [←div_one h⁻¹,div_one,inv_eq_one_div,le_div_iff₀ hp];linarith only [m.2.1,mul_comm h ‖mask h x‖]
    calc ‖mask h x‖^4=‖mask h x‖*‖mask h x‖^3:=by ring
         _≤_:=mul_le_mul a (pow_le_pow_left₀ (norm_nonneg _) m.1 3) (by positivity) (inv_pos.mpr hp).le
  have i4:Integrable (fun x=>‖mask h x‖^4) μ:=
    (im.const_mul h⁻¹).mono' ((wmeas.norm.pow_const (4:ℕ)).aestronglyMeasurable)
      (ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (norm_nonneg _) 4)] using fourth x))
  refine ⟨i4,?_⟩
  have bound:=integral_mono i4 (im.const_mul h⁻¹) fourth
  rw [integral_const_mul] at bound
  exact bound.trans ((mul_le_mul_of_nonneg_left mb (inv_pos.mpr hp).le).trans_eq (by dsimp [J];ring))
end SelfNormalized.EmpiricalOrdinary
