import SampleLaplace
open MeasureTheory Set Real
open scoped BigOperators ProbabilityTheory
noncomputable section
namespace SelfNormalized.CoarseSample
open Specification Experiments

theorem cut_odd (z:ℝ):cut (-z)= -cut z :=by by_cases h:|z|≤1 <;> simp [cut,h]
theorem cut_le_one (z:ℝ):cut z≤1:=by
  by_cases h:|z|≤1
  · simpa [cut,h] using (le_abs_self _).trans h
  · simp [cut,h]
theorem bad_le_one (z:ℝ):bad z≤1:=by unfold bad;split <;> norm_num
private theorem bad_nn (z:ℝ):0≤bad z:=by unfold bad;split <;> norm_num
private theorem bad_sq (z:ℝ):(bad z)^2=bad z:=by unfold bad;split <;> norm_num

theorem iid_chernoff {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ] (n:ℕ)
    (f:Ω→ℝ) (fm:Measurable f) {U v:ℝ} (fu:∀x,f x≤U) (mg:(∫x,exp (f x) ∂μ)≤exp v) (t:ℝ) :
    (Measure.pi fun _:Fin n=>μ).real {x:Fin n→Ω| t≤∑i,f (x i)} ≤ exp (n*v-t) :=by
  classical
  let a:=Measure.pi (fun _:Fin n=>μ)
  let S:Set (Fin n→Ω):={x|t≤∑i,f (x i)}
  have meas:MeasurableSet S:=measurableSet_le measurable_const (Finset.measurable_sum _ (fun i _=>fm.comp (measurable_pi_apply i)))
  let g (x:Fin n→Ω):=exp (∑i,f (x i))
  have ig:Integrable g a :=by
    apply (integrable_const (μ:=a) (exp (n*U))).mono' ((Finset.measurable_sum _ (fun i _=>fm.comp (measurable_pi_apply i))).exp.aestronglyMeasurable)
    apply ae_of_all;intro x;rw [Real.norm_eq_abs,abs_of_pos (exp_pos _)];apply exp_le_exp.mpr
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>fu (x i))
  have rep:(∫x,g x ∂a)=(∫x,exp (f x) ∂μ)^n:=by
    letI : MeasureSpace Ω:=⟨μ⟩
    letI : IsProbabilityMeasure (volume:Measure Ω):=inferInstanceAs (IsProbabilityMeasure μ)
    dsimp only [g,a];simp_rw [exp_sum]
    simpa only [Fintype.card_fin] using integral_fintype_prod_eq_pow (Fin n) (fun x=>exp (f x))
  have dom (x:Fin n→Ω):S.indicator (1: (Fin n→Ω)→ℝ) x ≤ exp (-t)*g x :=by
    by_cases hx:x∈S
    · rw [indicator_of_mem hx,Pi.one_apply];dsimp [g];rw [←exp_add];apply one_le_exp;change t≤_ at hx;linarith
    · rw [indicator_of_not_mem hx];positivity
  have z:=integral_mono ((integrable_const _).indicator meas) (ig.const_mul (exp (-t))) dom
  change (∫x, S.indicator 1 x ∂a) ≤ ∫x,exp (-t)*g x ∂a at z
  rw [integral_indicator_one meas,integral_const_mul,rep] at z
  have b:=pow_le_pow_left₀ (integral_nonneg (fun y=> (exp_pos (f y)).le)) mg n
  apply z.trans ((mul_le_mul_of_nonneg_left b (exp_pos _).le).trans_eq _)
  rw [←Real.exp_nat_mul,←exp_add];congr 1;ring

theorem abs_root_le {n} (x:Fin n→ℝ): |SignTail.root x|≤sqrt n :=by
  let V:=sqrt (∑i,(x i)^2)
  have vv:0≤V:=sqrt_nonneg _
  have c:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin n)) (fun _i:Fin n=>(1:ℝ)) x
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at c
  by_cases vp:V=0
  · change |(∑i,x i)/V|≤_;simp [vp]
  have sv:(∑i,(x i)^2)=V^2:=(sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)).symm
  have sqn:=sq_sqrt (show 0≤(n:ℝ) by positivity)
  have cs:|∑i,x i|≤sqrt n*V:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,sqn,←sv];exact c
  change |(∑i,x i)/V|≤_
  rw [abs_div,abs_of_nonneg vv];exact (div_le_iff₀ (lt_of_le_of_ne vv (Ne.symm vp))).2 cs

/-- Crossing the root threshold entails one of four exponentially testable events. -/
theorem four_events {n:ℕ} (hn:0<n) (x:Fin n→ℝ) {h a:ℝ} (hh:0<h) (ha:0<a) (large:h < abs (SignTail.root x)) :
    let β:=h/(16*sqrt n);let v:ℝ:=h^2/64
    (v≤∑i,cut (β*x i)) ∨ (v≤∑i,cut (-β*x i)) ∨ (h^2/4≤∑i,bad (β*x i)) ∨ (-(a^2)*(n:ℝ)/4≤∑i,-(a*x i)^2) :=by
  intro β v
  have np:0<sqrt (n:ℝ):=sqrt_pos.mpr (by positivity)
  have bp:0<β:=by dsimp [β];positivity
  have eqβ:β*sqrt n=h/16:=by dsimp only [β];field_simp;ring
  let b (i:Fin n):=bad (β*x i)
  let V:=sqrt (∑i,(x i)^2)
  have vn:0≤V:=sqrt_nonneg _
  have vs:V^2=∑i,(x i)^2:=sq_sqrt (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have negs:(∑i,-(a*x i)^2)= -a^2*V^2:=by
    dsimp only [b];simp_rw [mul_pow];rw [Finset.sum_neg_distrib,←Finset.mul_sum,vs];ring
  by_contra! contra
  obtain ⟨up,down,big,vlow⟩:=contra
  rw [negs] at vlow
  have den: sqrt n/2≤V:=by
    have c: n/4≤V^2:=by nlinarith only [vlow,mul_neg_of_pos_of_neg (sq_pos_of_pos ha) (show n/4-V^2<0 by by_contra! z;nlinarith [mul_nonneg (sq_nonneg a) z])]
    nlinarith [sq_sqrt (show 0≤(n:ℝ) by positivity),mul_nonneg (show 0≤V+sqrt n/2 by positivity) (show 0≤V+sqrt n/2 by positivity)]
  have vp:0<V:=by linarith
  change h < abs ((∑i,x i)/V) at large
  rw [abs_div,abs_of_nonneg vn,lt_div_iff₀ vp] at large
  have tail : |∑i,b i*x i|≤(h/2)*V:=by
    have c:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin n)) b x
    simp only [b,bad_sq] at c
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow,vs]
    apply c.trans (mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _=>sq_nonneg _))
    nlinarith
  have negadd (i:Fin n):cut (-β*x i)= -cut (β*x i):=by rw [neg_mul,cut_odd]
  simp_rw [negadd] at down;rw [Finset.sum_neg_distrib] at down
  have cutabs:|∑i,cut (β*x i)|≤v:=(abs_le.mpr ⟨by linarith,up.le⟩)
  have split:(β*∑i,x i)=(∑i,cut (β*x i))+β*(∑i,b i*x i):= by
    rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl;intro i _;by_cases lg:|β*x i|≤1 <;> simp [b,cut,bad,lg]
  have rootbd:β*|∑i,x i| ≤ v+β*(h/2*V):=by
    rw [←abs_of_pos bp,←abs_mul,abs_of_pos bp,split]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos bp];exact add_le_add cutabs (mul_le_mul_of_nonneg_left tail bp.le)
  have mid:v ≤ β*(h/2*V):=by
    have :=mul_le_mul_of_nonneg_left den (show 0≤β*(h/2) by positivity)
    dsimp [v];nlinarith only [this,congrArg (fun z:ℝ=>z*h) eqβ]
  nlinarith only [mul_lt_mul_of_pos_left large bp,rootbd,mid]

end SelfNormalized.CoarseSample
