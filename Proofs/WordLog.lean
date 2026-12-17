import CommutingSymbol

noncomputable section
open Complex MeasureTheory Filter Metric
open scoped BigOperators Topology NNReal ContDiff
namespace SelfNormalized.ProjectionDisk
open Specification Experiments

abbrev TaylorAt (F:ℂ→ℂ) (a:ℕ→ℂ) := HasFPowerSeriesAt F (FormalMultilinearSeries.ofScalars ℂ a) 0

theorem taylor_mul {F G:ℂ→ℂ} {a b:ℕ→ℂ} (hf:TaylorAt F a) (hg:TaylorAt G b) :
    TaylorAt (fun t=>F t*G t) (fun d=>∑ i∈Finset.range (d+1),a i*b (d-i)) := by
  apply hasFPowerSeriesAt_iff.mpr
  filter_upwards [hasFPowerSeriesAt_iff.mp hf,hasFPowerSeriesAt_iff.mp hg] with z f g
  simp only [FormalMultilinearSeries.coeff_ofScalars,zero_add,smul_eq_mul] at f g ⊢
  have e:=hasSum_sum_range_mul_of_summable_norm f.summable.norm g.summable.norm
  rw [f.tsum_eq,g.tsum_eq] at e
  apply e.congr_fun;intro n
  rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro j hj
  rw [show z^n=z^j*z^(n-j) by rw [←pow_add];congr 1; have:=Finset.mem_range.mp hj;omega]
  ring

theorem taylor_pow {F:ℂ→ℂ} {a:ℕ→ℂ} (hf:TaylorAt F a) (k:ℕ) :
    TaylorAt (fun t=>(F t)^k) (coeffPower a k) := by
  induction k with
  | zero=>
    apply hasFPowerSeriesAt_iff.mpr;filter_upwards with z
    have h:HasSum (fun j:ℕ=>if j=0 then (1:ℂ) else 0) 1 :=hasSum_ite_eq _ _
    simp only [pow_zero]
    apply h.congr_fun;intro j;by_cases jj:j=0 <;>simp [coeffPower,jj]
  | succ k ih=>
    simpa only [pow_succ',coeffPower] using taylor_mul hf ih

/-- The ordered-composition and ordinary repeated-convolution evaluations
are identical at each physical degree.  Inner coefficients may be any
analytic germ having zero constant value. -/
theorem compose_as_word_powers {F:ℂ→ℂ} {a:ℕ→ℂ} (hf:TaylorAt F a) (f0:F 0=0)
    (outer:ℕ→ℂ) (d:ℕ) :
    scalarCompose outer a d = ∑ k:Fin (d+1),outer k.val*coeffPower a k.val d := by
  classical
  let G:=finitePolynomial (fun i:Fin (d+1)=>outer i.val) (fun i=>i.val)
  let b:=polyLayer (fun i:Fin (d+1)=>outer i.val) (fun i=>i.val)
  have hG : HasFPowerSeriesAt G (FormalMultilinearSeries.ofScalars ℂ b) (F 0) := by
    rw [f0];exact finitePolynomial_series _ _
  have h1:=finiteCompose_scalar hf hG
  let c:=fun r:ℕ=>∑ k:Fin (d+1),outer k.val*coeffPower a k.val r
  have h2:TaylorAt (G ∘ F) c := by
    apply hasFPowerSeriesAt_iff.mpr
    have h (i:Fin (d+1)) := hasFPowerSeriesAt_iff.mp (taylor_pow hf i.val)
    filter_upwards [Filter.eventually_all.mpr h] with z hz
    simp only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add] at hz ⊢
    have e:=hasSum_sum (s:=(Finset.univ : Finset (Fin (d+1)))) (fun i _=>(hz i).mul_left (outer i.val))
    change HasSum _ (∑ i:Fin (d+1), outer i.val*(F z)^i.val)
    apply e.congr_fun;intro j
    simp only [c,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro i _;ring
  have eq:=congrArg (fun P:FormalMultilinearSeries ℂ ℂ ℂ=>P.coeff d) (h1.eq_formalMultilinearSeries h2)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at eq
  refine Eq.trans ?_ eq
  unfold scalarCompose
  apply Finset.sum_congr rfl;intro u _
  congr 1
  let j:Fin (d+1):=⟨u.length,by have:=u.length_le;omega⟩
  have cond (i:Fin (d+1)) : (i.val=u.length)↔ i=j :=by simp only [j,Fin.ext_iff]
  simp [b,polyLayer,cond,j]

/-- Algebraic specialization at an arbitrary scalar sequence with a zero
constant term. The auxiliary polynomial supplies a germ for each degree. -/
theorem compose_finite_powers (outer a:ℕ→ℂ) (a0:a 0=0) (d:ℕ) :
    scalarCompose outer a d = ∑ k:Fin (d+1),outer k.val*coeffPower a k.val d := by
  let f:=finitePolynomial (fun i:Fin (d+1)=>a i.val) (fun i=>i.val)
  let b:=polyLayer (fun i:Fin (d+1)=>a i.val) (fun i=>i.val)
  have bound (j:ℕ) (jj:j≤d) : b j=a j := by
    let t:Fin (d+1):=⟨j,by omega⟩
    have e(i:Fin (d+1)):(i.val=j)↔i=t :=by simp only [t,Fin.ext_iff]
    simp [b,polyLayer,e,t]
  have h0:f 0=0 := by
    unfold f finitePolynomial;apply Finset.sum_eq_zero;intro i _
    by_cases h:i.val=0 <;>simp [h,a0,zero_pow]
  have h:=compose_as_word_powers (F:=f) (a:=b) (finitePolynomial_series _ _) h0 outer d
  have pwr (k j:ℕ) (jj:j≤d) : coeffPower b k j=coeffPower a k j := by
    induction k generalizing j with
    | zero=>rfl
    | succ k ih=>
      unfold coeffPower;apply Finset.sum_congr rfl;intro i hi
      rw [bound i (by have:=Finset.mem_range.mp hi;omega),ih _ (by omega)]
  have co:scalarCompose outer a d=scalarCompose outer b d := by
    unfold scalarCompose;apply Finset.sum_congr rfl;intro c _
    congr 1;apply Finset.prod_congr rfl;intro i _;exact (bound _ (c.blocksFun_le i)).symm
  rw [co,h];apply Finset.sum_congr rfl;intro i _;rw [pwr _ _ (by rfl)]

theorem eval_logRow {p} (P:RowLaw p) (z:Slot p→ℂ) (d:ℕ) :
    termsAt z (logRow P d)=scalarCompose logTaylor (fun j=>termsAt z (rowPlus P j)) d := by
  let a:=fun j=>termsAt z (rowPlus P j)
  have a0:a 0=0 :=by simp [a,rowPlus,termsAt]
  rw [compose_finite_powers _ _ a0 d,Fin.sum_univ_eq_sum_range (fun k=>logTaylor k*coeffPower a k d) (d+1),Finset.sum_range_succ',show logTaylor 0=0 by simp [logTaylor],zero_mul,add_zero]
  unfold logRow termsAt
  rw [flat_sum_at,←List.sum_toFinset _ List.nodup_range]
  have lr:(List.range d).toFinset=Finset.range d := by ext i;simp
  rw [lr]
  apply Finset.sum_congr rfl;intro i _
  change termsAt z (termScale _ (jetPow (rowPlus P) (i+1) d))=_
  rw [eval_scale,eval_jetPow]
  simp only [logTaylor,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one]
  push_cast
  rw [show i+1+1=i+2 by omega,pow_add]
  ring
end SelfNormalized.ProjectionDisk
