import EmpiricalMarkedCounts
open MeasureTheory ProbabilityTheory Real Set Finset Filter
open scoped BigOperators Topology
noncomputable section
namespace SelfNormalized.EmpiricalContamination

private theorem descending_ratio (j:ℕ):
    Tendsto (fun n:ℕ=>(n.descFactorial j:ℝ)/(n:ℝ)^j) atTop (𝓝 1):=by
  induction j with
  | zero=>simp
  | succ k ih=>
    have ninf:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
    have f:Tendsto (fun n:ℕ=>1-(k:ℝ)/n) atTop (𝓝 1):=by
      simpa only [sub_zero] using ((tendsto_const_nhds (x:=1)).sub (tendsto_const_nhds.div_atTop ninf : Tendsto (fun n:ℕ=>(k:ℝ)/n) atTop (𝓝 0)))
    have mul:=f.mul ih
    simp only [one_mul] at mul
    apply mul.congr'
    filter_upwards [eventually_ge_atTop k,eventually_ge_atTop 1] with n nk np
    have nz:(n:ℝ)≠0:=by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt (show 0<n by omega)))
    rw [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub nk,pow_succ]
    field_simp [nz];ring <;> simp

/-- Poisson limit of the exact conditional count law when the *number* of
marked parent rows stays fixed and the resample draws n rows. -/
theorem binomial_poisson_limit (k j:ℕ):
    Tendsto (fun n:ℕ=>(n.choose j:ℝ)*((k:ℝ)/n)^j*(1-(k:ℝ)/n)^(n-j)) atTop
      (𝓝 ((k:ℝ)^j/(j.factorial:ℝ)*exp (-(k:ℝ)))) :=by
  have ninf:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
  have base:Tendsto (fun n:ℕ=>1-(k:ℝ)/n) atTop (𝓝 1):=by
    simpa only [sub_zero] using ((tendsto_const_nhds (x:=1)).sub (tendsto_const_nhds.div_atTop ninf : Tendsto (fun n:ℕ=>(k:ℝ)/n) atTop (𝓝 0)))
  have total:Tendsto (fun n:ℕ=>(1-(k:ℝ)/n)^n) atTop (𝓝 (exp (-(k:ℝ)))):=by
    simpa only [neg_div,sub_eq_add_neg] using tendsto_one_plus_div_pow_exp (-(k:ℝ))
  have tail:Tendsto (fun n:ℕ=>(1-(k:ℝ)/n)^(n-j)) atTop (𝓝 (exp (-(k:ℝ)))):=by
    have rat:=total.div (base.pow j) (by simp)
    simp only [one_pow,div_one] at rat
    apply rat.congr'
    filter_upwards [eventually_ge_atTop j,eventually_gt_atTop k] with n nj nk
    have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    have kk:(k:ℝ)<n:=by exact_mod_cast nk
    have B:0<1-(k:ℝ)/n:=sub_pos.mpr ((div_lt_one np).mpr kk)
    change (1-(k:ℝ)/n)^n/(1-(k:ℝ)/n)^j=(1-(k:ℝ)/n)^(n-j)
    rw [div_eq_iff (pow_ne_zero _ B.ne'),←pow_add,Nat.sub_add_cancel nj]
  have C:= (descending_ratio j).const_mul ((k:ℝ)^j/(j.factorial:ℝ))
  simp only [mul_one] at C
  apply (C.mul tail).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have np:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have jp:(j.factorial:ℝ)≠0:=by exact_mod_cast Nat.factorial_ne_zero j
  congr 1
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul,div_pow]
  field_simp;ring

/-- Application to the actual nested resampling table. A sequence of marked
subsets may be chosen anew at each n; only its eventual size matters. -/
theorem empirical_poisson_limit (k j:ℕ)(S:∀n:ℕ,Finset (Fin (n+1)))
    (size:∀ᶠn in atTop,(S n).card=k):
    Tendsto (fun n:ℕ=>(Measure.pi (fun _:Fin (n+1)=>EmpiricalTwoBands.indexLaw (n+1))).real
      {z:Fin (n+1)→Fin (n+1)|(hitRows (S n:Set (Fin (n+1))) z).card=j})
      atTop (𝓝 ((k:ℝ)^j/(j.factorial:ℝ)*exp (-(k:ℝ)))):=by
  apply ((binomial_poisson_limit k j).comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards [size] with n sn
  rw [empirical_hit_count,sn];rfl
end SelfNormalized.EmpiricalContamination
#print axioms SelfNormalized.EmpiricalContamination.empirical_poisson_limit
